module

@[expose] public section

/-!
# Majority margins with a fixed number of voters: complete proofs

This file contains the whole development: every definition, every lemma and the proofs of the six
theorems stated in `Challenge.lean`. It imports nothing beyond the Lean core library.

How the proof goes. The grid argument adapts Lemma 8 of Brandt and Frank, arXiv:2611.27965v1.

1. `ramsey` and `ramsey_multi`: Ramsey's theorem for finite lists, then for finitely many two-valued
   tests at once.
2. `regular`: on a large grid `Fin d → Fin L`, Ramsey's theorem gives a set of levels on which each
   ranking compares two points that differ in every coordinate according only to the signs of the
   coordinate differences.
3. `dictator`: a test `F` on sign vectors that changes value when all signs are reversed, and
   whose two classes are closed under intersection, depends on a single coordinate. Transitivity of
   a ranking gives this closure, so on the chosen levels each voter follows one coordinate, in one
   of the two directions, for points that differ in every coordinate.
4. `grid_margin`: `linear_margin` then writes the margin of a duel as a sum of signs weighted by integers,
   one weight for each coordinate. The majority tournament forces every weight to be at least 1
   (`half` gives the sign vectors that are used), so the duel in which all signs are positive has
   margin at least `2u+1`.
5. The six theorems follow from `grid_margin` and from `pad` and `margin_bounds`, which concern
   added pairs of opposite voters and the size of a margin.
-/

/-! Ramsey for sublists, two colours, then finitely many tests at once. -/
namespace SmallCommittees

theorem length_filter_add {α} (f : α → Bool) (l : List α) :
    (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h] <;> omega

/-- `H` is homogeneous of colour `b` for the `r`-element sublists. -/
def Homog (c : List Nat → Bool) (r : Nat) (H : List Nat) (b : Bool) : Prop :=
  ∀ t, t.Sublist H → t.length = r → c t = b

def Ram (r : Nat) : Prop :=
  ∀ m, ∃ L, ∀ (c : List Nat → Bool) (S : List Nat), S.Nodup → L ≤ S.length →
    ∃ H, H.Sublist S ∧ H.length = m ∧ ∃ b, Homog c r H b

theorem ram_zero : Ram 0 := by
  intro m
  refine ⟨m, fun c S _ hS => ⟨S.take m, List.take_sublist _ _, by simp; omega, c [], ?_⟩⟩
  intro t _ h0
  rw [List.length_eq_zero_iff.mp h0]

/-- End-homogeneous lists: the colour of `a :: t` depends only on `a`. -/
theorem end_homog {r} (hr : Ram r) : ∀ m, ∃ L, ∀ (c : List Nat → Bool) (S : List Nat),
    S.Nodup → L ≤ S.length → ∃ H, H.Sublist S ∧ H.length = m ∧
      ∃ f : Nat → Bool, ∀ a t, (a :: t).Sublist H → t.length = r → c (a :: t) = f a := by
  intro m
  induction m with
  | zero =>
    refine ⟨0, fun c S _ _ => ⟨[], List.nil_sublist _, rfl, fun _ => true, ?_⟩⟩
    intro a t h _
    cases h
  | succ m ih =>
    obtain ⟨L1, h1⟩ := ih
    obtain ⟨L2, h2⟩ := hr L1
    refine ⟨L2 + 1, fun c S hS hL => ?_⟩
    cases S with
    | nil => simp at hL
    | cons a S =>
      have hS' := List.nodup_cons.mp hS
      obtain ⟨H1, s1, l1, b, hb⟩ := h2 (fun t => c (a :: t)) S hS'.2 (by simpa using hL)
      obtain ⟨H, s, l, f, hf⟩ := h1 c H1 (hS'.2.sublist s1) (by omega)
      refine ⟨a :: H, (s.trans s1).cons_cons a, by simp [l], fun x => if x = a then b else f x, ?_⟩
      intro x t hx ht
      have haH : a ∉ H := fun h => hS'.1 ((s.trans s1).subset h)
      cases hx with
      | cons _ hx =>
        have : x ∈ H := hx.subset (List.mem_cons_self)
        have hne : x ≠ a := fun e => haH (e ▸ this)
        simp [hne, hf x t hx ht]
      | cons_cons _ hx =>
        simpa using hb t (hx.trans s) ht

theorem ram_succ {r} (hr : Ram r) : Ram (r+1) := by
  intro m
  obtain ⟨L, h⟩ := end_homog hr (2*m)
  refine ⟨L, fun c S hS hL => ?_⟩
  obtain ⟨H, s, l, f, hf⟩ := h c S hS hL
  have key : ∀ (g : Nat → Bool) (b : Bool), (∀ x, g x = true → f x = b) →
      m ≤ (H.filter g).length →
      ∃ H, H.Sublist S ∧ H.length = m ∧ ∃ b, Homog c (r+1) H b := by
    intro g b hg hm
    refine ⟨(H.filter g).take m, ((List.take_sublist _ _).trans List.filter_sublist).trans s,
      by simp; omega, b, ?_⟩
    intro t ht hl
    cases t with
    | nil => simp at hl
    | cons a t =>
      have h1 := ht.trans (List.take_sublist _ _)
      have ha : a ∈ H.filter g := h1.subset List.mem_cons_self
      rw [hf a t (h1.trans List.filter_sublist) (by simpa using hl)]
      exact hg a (List.mem_filter.mp ha).2
  have hsum := length_filter_add f H
  by_cases hm : m ≤ (H.filter f).length
  · exact key f true (fun _ h => h) hm
  · exact key (fun x => !f x) false (fun x h => by simpa using h) (by omega)

theorem ramsey : ∀ r, Ram r
  | 0 => ram_zero
  | r+1 => ram_succ (ramsey r)

/-- Ramsey for at most `n` two-valued tests simultaneously. -/
theorem ramsey_multi (r m : Nat) : ∀ n, ∃ L, ∀ (cs : List (List Nat → Bool)), cs.length ≤ n →
    ∀ (S : List Nat), S.Nodup → L ≤ S.length →
    ∃ H, H.Sublist S ∧ H.length = m ∧ ∀ c ∈ cs, ∃ b, Homog c r H b := by
  intro n
  induction n with
  | zero =>
    refine ⟨m, fun cs hcs S _ hL => ⟨S.take m, List.take_sublist _ _, by simp; omega, ?_⟩⟩
    have : cs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | succ n ih =>
    obtain ⟨L1, h1⟩ := ih
    obtain ⟨L2, h2⟩ := ramsey r L1
    refine ⟨max L1 L2, fun cs hcs S hS hL => ?_⟩
    cases cs with
    | nil => exact h1 [] (by simp) S hS (by omega)
    | cons c cs =>
      obtain ⟨H1, s1, l1, b, hb⟩ := h2 c S hS (by omega)
      obtain ⟨H, s, l, hH⟩ := h1 cs (by simpa using hcs) H1 (hS.sublist s1) (by omega)
      refine ⟨H, s.trans s1, l, ?_⟩
      intro c' hc'
      rcases List.mem_cons.mp hc' with e | e
      · subst e; exact ⟨b, fun t ht hl => hb t (ht.trans s) hl⟩
      · exact hH c' e


/-! Rankings, profiles, margins. -/

/-- A ranking: a strict linear order. -/
structure Ranking (V : Type) where
  before : V → V → Bool
  irrefl : ∀ x, before x x = false
  trans : ∀ x y z, before x y = true → before y z = true → before x z = true
  total : ∀ x y, x ≠ y → before x y = true ∨ before y x = true

theorem Ranking.flip {V} (r : Ranking V) {x y : V} (h : x ≠ y) :
    r.before y x = !r.before x y := by
  cases h1 : r.before x y <;> cases h2 : r.before y x <;> simp
  · rcases r.total x y h with h | h <;> simp_all
  · have := r.trans x y x h1 h2
    simp [r.irrefl] at this

theorem r_flip_aux {V} (r : Ranking V) {x y : V} (h : x ≠ y) (h' : r.before y x = true) :
    r.before x y = false := by
  have := r.flip h
  rw [h'] at this
  simpa using this.symm

/-- Votes for `x` against `y`, minus votes for `y` against `x`. -/
def margin {V} (p : List (Ranking V)) (x y : V) : Int :=
  (p.map fun r => if r.before x y then (1 : Int) else -1).sum

/-- The point of the grid with level `a i` in block `i` of `H`. -/
def pt {d L : Nat} (hL : 0 < L) (H : List Nat) (a : Fin d → Nat) : Fin d → Fin L :=
  fun i => ⟨H.getD (3 * i.1 + a i) 0 % L, Nat.mod_lt _ hL⟩

/-- The test attached to a ranking and a sign vector. -/
def test {d L : Nat} (hL : 0 < L) (r : Ranking (Fin d → Fin L)) (e : Fin d → Bool)
    (t : List Nat) : Bool :=
  r.before (fun i => ⟨t.getD (2 * i.1 + if e i then 0 else 1) 0 % L, Nat.mod_lt _ hL⟩)
    (fun i => ⟨t.getD (2 * i.1 + if e i then 1 else 0) 0 % L, Nat.mod_lt _ hL⟩)

def signs {d : Nat} (a b : Fin d → Nat) : Fin d → Bool := fun i => decide (a i < b i)

/-- If the test of a ranking for the sign vector `e` is constant on the levels in `H`, then the
ranking compares in the same way all pairs of points built on `H` whose sign vector is `e`. -/
theorem regular {d L : Nat} (hL : 0 < L) (r : Ranking (Fin d → Fin L)) (H : List Nat)
    (hH : H.length = 3 * d) (e : Fin d → Bool) (v : Bool)
    (hom : Homog (test hL r e) (2 * d) H v)
    (a b : Fin d → Nat) (ha : ∀ i, a i < 3) (hb : ∀ i, b i < 3) (hab : ∀ i, a i ≠ b i)
    (he : signs a b = e) : r.before (pt hL H a) (pt hL H b) = v := by
  have hdiv : ∀ k : Fin (2 * d), k.1 / 2 < d := fun k => by omega
  let g : Fin (2 * d) → Nat := fun k =>
    3 * (k.1 / 2) + if k.1 % 2 = 0 then min (a ⟨k.1/2, hdiv k⟩) (b ⟨k.1/2, hdiv k⟩)
      else max (a ⟨k.1/2, hdiv k⟩) (b ⟨k.1/2, hdiv k⟩)
  have hg : ∀ k, g k < H.length := by
    intro k
    have h1 := ha ⟨k.1/2, hdiv k⟩
    have h2 := hb ⟨k.1/2, hdiv k⟩
    have h3 := hdiv k
    simp only [g]; split <;> omega
  have mono : ∀ k l : Fin (2 * d), k.1 < l.1 → g k < g l := by
    intro k l hkl
    have h1 := ha ⟨k.1/2, hdiv k⟩
    have h2 := hb ⟨k.1/2, hdiv k⟩
    have h3 := hab ⟨k.1/2, hdiv k⟩
    by_cases hq : k.1 / 2 = l.1 / 2
    · have hF : (⟨l.1/2, hdiv l⟩ : Fin d) = ⟨k.1/2, hdiv k⟩ := Fin.ext hq.symm
      have hk0 : k.1 % 2 = 0 := by omega
      have hl0 : ¬ l.1 % 2 = 0 := by omega
      simp only [g, hF, hk0, hl0, ite_true, ite_false]; omega
    · simp only [g]; split <;> split <;> omega
  let is : List (Fin H.length) := List.ofFn fun k => ⟨g k, hg k⟩
  have hs : (is.map (H[·])).Sublist H := by
    apply List.map_getElem_sublist
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [is, List.getElem_ofFn]
    exact mono _ _ hij
  have hlen : (is.map (H[·])).length = 2 * d := by simp [is]
  have val : ∀ k (hk : k < 2 * d), (is.map (H[·])).getD k 0 = H.getD (g ⟨k, hk⟩) 0 := by
    intro k hk
    have h1 : k < (is.map (H[·])).length := by omega
    have h2 := hg ⟨k, hk⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2]
    simp [is]
  have := hom _ hs hlen
  rw [← this, test]
  have hi2 : ∀ i : Fin d, 2 * i.1 < 2 * d ∧ 2 * i.1 + 1 < 2 * d := fun i => by omega
  have e0 : ∀ i : Fin d, g ⟨2 * i.1, (hi2 i).1⟩ = 3 * i.1 + min (a i) (b i) := by
    intro i
    have : 2 * i.1 / 2 = i.1 := by omega
    simp [g, this]
  have e1 : ∀ i : Fin d, g ⟨2 * i.1 + 1, (hi2 i).2⟩ = 3 * i.1 + max (a i) (b i) := by
    intro i
    have h : (2 * i.1 + 1) / 2 = i.1 := by omega
    have h' : (2 * i.1 + 1) % 2 = 1 := by omega
    simp [g, h, h']
  congr 1
  · funext i
    have hne := hab i
    subst he
    apply Fin.ext
    simp only [pt, signs]
    by_cases h : a i < b i
    · simp only [h, decide_true, ite_true, Nat.add_zero, val _ (hi2 i).1, e0]
      rw [Nat.min_eq_left (by omega)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, val _ (hi2 i).2, e1]
      rw [Nat.max_eq_left (by omega)]
  · funext i
    have hne := hab i
    subst he
    apply Fin.ext
    simp only [pt, signs]
    by_cases h : a i < b i
    · simp only [h, decide_true, ite_true, val _ (hi2 i).2, e1]
      rw [Nat.max_eq_right (by omega)]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, Nat.add_zero, val _ (hi2 i).1, e0]
      rw [Nat.min_eq_right (by omega)]

/-! The dictator lemma. -/

/-- A test on sign vectors that is reversed by negation and whose two classes are closed under
intersection depends on a single coordinate `c`, in the direction given by `b`. -/
theorem dictator {d : Nat} (F : (Fin d → Bool) → Bool)
    (neg : ∀ e, F (fun i => !e i) = !F e)
    (inter : ∀ b e e', F e = b → F e' = b → F (fun i => e i && e' i) = b) :
    ∃ c : Fin d, ∃ b : Bool, ∀ e, F e = if e c then b else !b := by
  let b := F (fun _ => true)
  have empty : F (fun _ => false) = !b := by simpa using neg (fun _ => true)
  have init : ∀ n, n ≤ d → F (fun i => decide (i.1 < n)) = b →
      ∃ c : Fin d, F (fun i => decide (i = c)) = b := by
    intro n
    induction n with
    | zero =>
      intro _ h
      simp only [Nat.not_lt_zero, decide_false] at h
      rw [empty] at h
      cases hb : b <;> simp [hb] at h
    | succ n ih =>
      intro hn h
      by_cases h' : F (fun i => decide (i.1 < n)) = b
      · exact ih (by omega) h'
      · have h2 : F (fun i : Fin d => !decide (i.1 < n)) = b := by
          rw [neg]; cases hb : b <;> simp_all
        refine ⟨⟨n, by omega⟩, ?_⟩
        rw [← inter b _ _ h h2]
        congr 1; funext i
        rw [Bool.eq_iff_iff]
        simp [Fin.ext_iff]; omega
  obtain ⟨c, hc⟩ := init d (Nat.le_refl _) (by simp [b])
  have lose : ∀ e, e c = false → F e = !b := by
    intro e he
    by_cases h : F e = b
    · have := inter b _ _ hc h
      have h0 : (fun i => decide (i = c) && e i) = fun _ => false := by
        funext i
        by_cases hi : i = c
        · subst hi; simp [he]
        · simp [hi]
      rw [h0, empty] at this
      cases hb : b <;> simp [hb] at this
    · cases hb : b <;> simp_all
  refine ⟨c, b, fun e => ?_⟩
  cases he : e c
  · simpa using lose e he
  · have := lose (fun i => !e i) (by simp [he])
    rw [neg] at this
    simpa using this


/-! Finite sums over `Fin d`. -/

def sumF : (d : Nat) → (Fin d → Int) → Int
  | 0, _ => 0
  | d+1, f => f 0 + sumF d (fun i => f i.succ)

theorem sumF_add : ∀ {d} (f g : Fin d → Int), sumF d (fun i => f i + g i) = sumF d f + sumF d g
  | 0, _, _ => rfl
  | d+1, f, g => by simp only [sumF, sumF_add]; omega

theorem sumF_zero : ∀ d, sumF d (fun _ => 0) = 0
  | 0 => rfl
  | d+1 => by simp [sumF, sumF_zero d]

/-- Changing one entry changes the sum by the difference. -/
theorem sumF_change : ∀ {d} (f g : Fin d → Int) (c : Fin d), (∀ i, i ≠ c → f i = g i) →
    sumF d f - sumF d g = f c - g c
  | 0, _, _, c, _ => c.elim0
  | d+1, f, g, c, h => by
    simp only [sumF]
    induction c using Fin.cases with
    | zero =>
      have : (fun i : Fin d => f i.succ) = fun i => g i.succ := by
        funext i; exact h _ (Fin.succ_ne_zero i)
      rw [this]; omega
    | succ c =>
      have h0 := h 0 (Fin.succ_ne_zero c).symm
      have := sumF_change (fun i => f i.succ) (fun i => g i.succ) c
        (fun i hi => h _ (fun e => hi (Fin.succ_inj.mp e)))
      omega

theorem sumF_ge : ∀ {d} (f : Fin d → Int), (∀ i, 1 ≤ f i) → (d : Int) ≤ sumF d f
  | 0, _, _ => by simp [sumF]
  | d+1, f, h => by
    have h1 := sumF_ge (fun i => f i.succ) (fun i => h _)
    have h2 := h 0
    simp only [sumF]; omega

def sg (b : Bool) : Int := if b then 1 else -1

/-- Sum of signs of the initial segment of length `n`. -/
theorem sumF_init : ∀ (d n : Nat), n ≤ d →
    sumF d (fun i => sg (decide (i.1 < n))) = 2 * (n : Int) - d
  | 0, n, h => by simp [sumF]; omega
  | d+1, 0, _ => by
    have := sumF_init d 0 (by omega)
    simp only [sumF, sg, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ite_false] at this ⊢
    omega
  | d+1, n+1, h => by
    have := sumF_init d n (by omega)
    simp [sumF, sg] at this ⊢
    omega

/-- For `d = 2u+1` and every axis `i` there are `u` other axes. -/
theorem half (u : Nat) (i : Fin (2*u+1)) : ∃ e : Fin (2*u+1) → Bool, e i = false ∧
    sumF _ (fun j => sg (e j)) = -1 ∧
    sumF _ (fun j => sg (e j || decide (j = i))) = 1 := by
  have change : ∀ e : Fin (2*u+1) → Bool, e i = false →
      sumF _ (fun j => sg (e j || decide (j = i))) - sumF _ (fun j => sg (e j)) = 2 := by
    intro e he
    rw [sumF_change _ _ i (fun j hj => by simp [hj])]
    simp [he, sg]
  by_cases h : i.1 < u
  · refine ⟨fun j => decide (j.1 < u+1) && !decide (j = i), by simp, ?_⟩
    have h1 := change (fun j => decide (j.1 < u+1) && !decide (j = i)) (by simp)
    have h2 : (fun j : Fin (2*u+1) => sg ((decide (j.1 < u+1) && !decide (j = i)) || decide (j = i)))
        = fun j => sg (decide (j.1 < u+1)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        have : j.1 < u + 1 := by omega
        simp [this]
      · simp [hj]
    have h3 := sumF_init (2*u+1) (u+1) (by omega)
    simp only [h2, h3] at h1 ⊢
    omega
  · refine ⟨fun j => decide (j.1 < u), by simpa using h, ?_⟩
    have h1 := change (fun j => decide (j.1 < u)) (by simpa using h)
    have h3 := sumF_init (2*u+1) u (by omega)
    simp only [h3] at h1 ⊢
    omega

/-! Margins of a profile in which every voter follows one coordinate. -/

/-- If every voter follows one coordinate, the margin is a sum of signs with integer weights. -/
theorem linear_margin {d : Nat} {V : Type} (X Y : (Fin d → Bool) → V) :
    ∀ p : List (Ranking V),
    (∀ r ∈ p, ∃ c : Fin d, ∃ b : Bool, ∀ e, r.before (X e) (Y e) = if e c then b else !b) →
    ∃ h : Fin d → Int, ∀ e, margin p (X e) (Y e) = sumF d (fun i => h i * sg (e i)) := by
  intro p
  induction p with
  | nil => intro _; exact ⟨fun _ => 0, fun e => by simp [margin, sumF_zero]⟩
  | cons r p ih =>
    intro H
    obtain ⟨h, hh⟩ := ih (fun r hr => H r (List.mem_cons_of_mem _ hr))
    obtain ⟨c, b, hc⟩ := H r List.mem_cons_self
    refine ⟨fun i => h i + if i = c then sg b else 0, fun e => ?_⟩
    have h1 : margin (r :: p) (X e) (Y e) = sg (r.before (X e) (Y e)) + margin p (X e) (Y e) := by
      simp [margin, sg]
    have h2 := sumF_change (fun i => (h i + if i = c then sg b else 0) * sg (e i))
      (fun i => h i * sg (e i)) c (fun i hi => by simp [hi])
    rw [h1, hh, hc]
    simp only [ite_true] at h2
    have h3 : (h c + sg b) * sg (e c) - h c * sg (e c) = sg (if e c then b else !b) := by
      rw [Int.add_mul]
      cases e c <;> cases b <;> simp [sg] <;> omega
    rw [h3] at h2
    have h4 := h2
    simp only at h4 ⊢
    omega


/-! The grid theorem. -/

/-- All sign vectors. -/
def pats : (d : Nat) → List (Fin d → Bool)
  | 0 => [fun i => i.elim0]
  | d+1 => (pats d).flatMap fun e => [Fin.cases true e, Fin.cases false e]

theorem mem_pats : ∀ {d} (e : Fin d → Bool), e ∈ pats d
  | 0, e => by simp [pats]; funext i; exact i.elim0
  | d+1, e => by
    simp only [pats, List.mem_flatMap]
    refine ⟨fun i => e i.succ, mem_pats _, ?_⟩
    have : ∀ b, e 0 = b → e = Fin.cases b (fun i => e i.succ) := by
      intro b hb; funext i
      induction i using Fin.cases with
      | zero => exact hb
      | succ i => rfl
    cases hb : e 0
    · simp only [List.mem_cons]; exact Or.inr (Or.inl (this _ hb))
    · simp only [List.mem_cons]; exact Or.inl (this _ hb)

theorem length_tests {α β γ} (g : α → β → γ) (q : List β) : ∀ p : List α,
    (p.flatMap fun r => q.map (g r)).length = p.length * q.length
  | [] => by simp
  | a :: p => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      length_tests g q p, Nat.add_mul]; omega

theorem margin_ofFn {V : Type} (x y : V) : ∀ {d} (c : Fin d → Ranking V),
    margin (List.ofFn c) x y = sumF d (fun i => sg ((c i).before x y))
  | 0, _ => by simp [margin, sumF]
  | d+1, c => by
    have := margin_ofFn x y (fun i => c i.succ)
    simp only [margin] at this
    simp only [margin, List.ofFn_succ, List.map_cons, List.sum_cons, sumF, this, sg]

theorem pt_lt {d L : Nat} (hL : 0 < L) (H : List Nat) (hH : H.length = 3 * d)
    (hs : H.Pairwise (· < ·)) (hb : ∀ x ∈ H, x < L) (a b : Fin d → Nat) (i : Fin d)
    (hab : a i < b i) (h3 : b i < 3) : pt hL H a i < pt hL H b i := by
  have h1 : 3 * i.1 + a i < H.length := by omega
  have h2 : 3 * i.1 + b i < H.length := by omega
  have := (List.pairwise_iff_getElem.mp hs) _ _ h1 h2 (by omega)
  have l1 := hb _ (List.getElem_mem h1)
  have l2 := hb _ (List.getElem_mem h2)
  rw [Fin.lt_def]
  simp only [pt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2]
  exact this

/-- Main theorem. On a large grid, any `K` voters who reproduce the majority tournament of the
`2u+1` coordinate rankings have a duel of margin at least `2u+1`. -/
theorem grid_margin (u K : Nat) : ∃ L, 0 < L ∧
    ∀ c : Fin (2*u+1) → Ranking (Fin (2*u+1) → Fin L),
    (∀ i x y, x i < y i → (c i).before x y = true) →
    ∀ p : List (Ranking (Fin (2*u+1) → Fin L)), p.length = K →
    (∀ x y, x ≠ y → (0 < margin (List.ofFn c) x y ↔ 0 < margin p x y)) →
    ∃ x y, x ≠ y ∧ ((2*u+1 : Nat) : Int) ≤ margin p x y := by
  obtain ⟨L0, hR⟩ := ramsey_multi (2*(2*u+1)) (3*(2*u+1)) (K * (pats (2*u+1)).length)
  have hL : 0 < L0 + 1 := by omega
  refine ⟨L0+1, hL, fun c hc p hp hind => ?_⟩
  obtain ⟨H, hsub, hlen, hhom⟩ := hR (p.flatMap fun r => (pats (2*u+1)).map (test hL r))
    (by rw [length_tests, hp]; exact Nat.le_refl _) (List.range (L0+1)) List.nodup_range (by simp)
  have hs : H.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub
  have hb : ∀ x ∈ H, x < L0 + 1 := fun x hx => List.mem_range.mp (hsub.subset hx)
  have lt := fun a b i => pt_lt hL H hlen hs hb a b i
  have ne : ∀ a b : Fin (2*u+1) → Nat, (∀ i, a i < 3) → (∀ i, b i < 3) → (∀ i, a i ≠ b i) →
      pt hL H a ≠ pt hL H b := by
    intro a b ha hb hab h
    have i0 : Fin (2*u+1) := ⟨0, by omega⟩
    rcases Nat.lt_or_gt_of_ne (hab i0) with h' | h'
    · have := lt a b i0 h' (hb i0); rw [h] at this; exact absurd this (Fin.lt_irrefl _)
    · have := lt b a i0 h' (ha i0); rw [h] at this; exact absurd this (Fin.lt_irrefl _)
  let lx : (Fin (2*u+1) → Bool) → Fin (2*u+1) → Nat := fun e i => if e i then 0 else 1
  let ly : (Fin (2*u+1) → Bool) → Fin (2*u+1) → Nat := fun e i => if e i then 1 else 0
  have lx3 : ∀ e i, lx e i < 3 := by intro e i; simp only [lx]; split <;> omega
  have ly3 : ∀ e i, ly e i < 3 := by intro e i; simp only [ly]; split <;> omega
  have lxy : ∀ e i, lx e i ≠ ly e i := by intro e i; simp only [lx, ly]; split <;> omega
  have sxy : ∀ e, signs (lx e) (ly e) = e := by
    intro e; funext i; simp only [signs, lx, ly]; by_cases q : e i = true <;> simp [q]
  let X := fun e => pt hL H (lx e)
  let Y := fun e => pt hL H (ly e)
  have reg : ∀ r ∈ p, ∀ a b : Fin (2*u+1) → Nat, (∀ i, a i < 3) → (∀ i, b i < 3) →
      (∀ i, a i ≠ b i) → r.before (pt hL H a) (pt hL H b)
        = r.before (X (signs a b)) (Y (signs a b)) := by
    intro r hr a b ha hb hab
    obtain ⟨v, hv⟩ := hhom (test hL r (signs a b))
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, mem_pats _, rfl⟩⟩)
    rw [regular hL r H hlen _ v hv a b ha hb hab rfl,
      regular hL r H hlen _ v hv _ _ (lx3 _) (ly3 _) (lxy _) (sxy _)]
  have dict : ∀ r ∈ p, ∃ c : Fin (2*u+1), ∃ b : Bool, ∀ e,
      r.before (X e) (Y e) = if e c then b else !b := by
    intro r hr
    apply dictator (fun e => r.before (X e) (Y e))
    · intro e
      have h1 : X (fun i => !e i) = Y e := by
        simp only [X, Y]; congr 1; funext i; simp only [lx, ly]; by_cases q : e i = true <;> simp [q]
      have h2 : Y (fun i => !e i) = X e := by
        simp only [X, Y]; congr 1; funext i; simp only [lx, ly]; by_cases q : e i = true <;> simp [q]
      simp only [h1, h2]
      exact r.flip (ne _ _ (lx3 e) (ly3 e) (lxy e))
    · intro b e e' h h'
      let a1 : Fin (2*u+1) → Nat := fun i => if e i then (if e' i then 0 else 1) else 2
      let a2 : Fin (2*u+1) → Nat := fun i =>
        if e i then (if e' i then 1 else 2) else (if e' i then 0 else 1)
      let a3 : Fin (2*u+1) → Nat := fun i =>
        if e i then (if e' i then 2 else 0) else (if e' i then 1 else 0)
      have b1 : ∀ i, a1 i < 3 := by intro i; simp only [a1]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have b2 : ∀ i, a2 i < 3 := by intro i; simp only [a2]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have b3 : ∀ i, a3 i < 3 := by intro i; simp only [a3]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have n12 : ∀ i, a1 i ≠ a2 i := by
        intro i; simp only [a1, a2]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have n23 : ∀ i, a2 i ≠ a3 i := by
        intro i; simp only [a2, a3]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have n13 : ∀ i, a1 i ≠ a3 i := by
        intro i; simp only [a1, a3]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have s12 : signs a1 a2 = e := by
        funext i; simp only [signs, a1, a2]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have s23 : signs a2 a3 = e' := by
        funext i; simp only [signs, a2, a3]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have s13 : signs a1 a3 = fun i => e i && e' i := by
        funext i; simp only [signs, a1, a3]; by_cases q : e i = true <;> by_cases q' : e' i = true <;> simp [q, q']
      have r12 := reg r hr a1 a2 b1 b2 n12
      have r23 := reg r hr a2 a3 b2 b3 n23
      have r13 := reg r hr a1 a3 b1 b3 n13
      rw [s12] at r12; rw [s23] at r23; rw [s13] at r13
      show r.before (X fun i => e i && e' i) (Y fun i => e i && e' i) = b
      rw [← r13]; rw [← r12] at h; rw [← r23] at h'
      cases b
      · have f12 := r.flip (ne _ _ b1 b2 n12)
        have f23 := r.flip (ne _ _ b2 b3 n23)
        have f13 := r.flip (ne _ _ b1 b3 n13)
        rw [h] at f12; rw [h'] at f23
        have := r.trans _ _ _ f23 f12
        rw [this] at f13
        simpa using f13.symm
      · exact r.trans _ _ _ h h'
  obtain ⟨h, hh⟩ := linear_margin X Y p dict
  have coord : ∀ e, margin (List.ofFn c) (X e) (Y e) = sumF _ (fun i => sg (e i)) := by
    intro e
    rw [margin_ofFn]
    congr 1; funext i; congr 1
    cases he : e i
    · have h1 := hc i (Y e) (X e) (lt _ _ i (by simp [lx, ly, he]) (lx3 e i))
      rw [r_flip_aux (c i) (ne _ _ (lx3 e) (ly3 e) (lxy e)) h1]
    · exact hc i (X e) (Y e) (lt _ _ i (by simp [lx, ly, he]) (ly3 e i))
  have pos : ∀ i, 1 ≤ h i := by
    intro i
    obtain ⟨e, he, m1, m2⟩ := half u i
    have i1 := hind (X e) (Y e) (ne _ _ (lx3 e) (ly3 e) (lxy e))
    let e2 := fun j => e j || decide (j = i)
    have i2 := hind (X e2) (Y e2) (ne _ _ (lx3 e2) (ly3 e2) (lxy e2))
    rw [coord, hh, m1] at i1
    rw [coord, hh, m2] at i2
    have ch := sumF_change (fun j => h j * sg (e2 j)) (fun j => h j * sg (e j)) i
      (fun j hj => by simp [e2, hj])
    have v1 : sg (e2 i) = 1 := by simp [e2, sg]
    have v0 : sg (e i) = -1 := by simp [he, sg]
    simp only [v1, v0] at ch
    have := i2.mp (by omega)
    have : ¬ 0 < sumF _ (fun j => h j * sg (e j)) := fun q => by have := i1.mpr q; omega
    omega
  refine ⟨X fun _ => true, Y fun _ => true, ne _ _ (lx3 _) (ly3 _) (lxy _), ?_⟩
  rw [hh]
  have := sumF_ge h pos
  simpa [sg] using this


/-! Statements of the published questions. -/

/-- A finite set of options, given by a list containing all of them. -/
def FiniteOptions (V : Type) : Prop := ∃ l : List V, ∀ v, v ∈ l

/-- A tournament: every duel between two distinct options has exactly one winner. -/
def IsTournament {V : Type} (T : V → V → Bool) : Prop :=
  (∀ x, T x x = false) ∧ ∀ x y, x ≠ y → T y x = !T x y

/-- `T` is the majority tournament of the profile `p`. -/
def Induces {V : Type} (p : List (Ranking V)) (T : V → V → Bool) : Prop :=
  ∀ x y, x ≠ y → (T x y = true ↔ 0 < margin p x y)

/-- `T` is produced by some `k` voters. -/
def Inducible {V : Type} (k : Nat) (T : V → V → Bool) : Prop :=
  ∃ p : List (Ranking V), p.length = k ∧ Induces p T

/-- `T` is produced by some `k` voters, no duel being won by more than `t` votes. -/
def InducibleWithMargin {V : Type} (k t : Nat) (T : V → V → Bool) : Prop :=
  ∃ p : List (Ranking V), p.length = k ∧ Induces p T ∧ ∀ x y, x ≠ y → margin p x y ≤ (t : Int)

/-- Conjecture 3 of arXiv:2609.13924 for a given `k`. -/
def Conjecture3 (k : Nat) : Prop :=
  ∀ (V : Type), FiniteOptions V → ∀ T : V → V → Bool, IsTournament T →
    Inducible k T → InducibleWithMargin (k+2) 1 T

/-- Conjecture 8.1 of arXiv:2607.26690: the margin hierarchy is strict. The inclusion itself is
immediate from the definition; this is the existence of a tournament in the difference. -/
def Conjecture81 : Prop :=
  ∀ m t : Nat, m % 2 = 1 → t % 2 = 1 → t + 2 ≤ m →
    ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool, IsTournament T ∧
      InducibleWithMargin m (t+2) T ∧ ¬ InducibleWithMargin m t T

/-! Auxiliary facts on margins. -/

theorem margin_cons {V : Type} (r : Ranking V) (p : List (Ranking V)) (x y : V) :
    margin (r :: p) x y = sg (r.before x y) + margin p x y := by simp [margin, sg]

theorem margin_append {V : Type} (p q : List (Ranking V)) (x y : V) :
    margin (p ++ q) x y = margin p x y + margin q x y := by simp [margin]

theorem margin_swap {V : Type} {x y : V} (h : x ≠ y) : ∀ p : List (Ranking V),
    margin p y x = - margin p x y
  | [] => by simp [margin]
  | r :: p => by
    rw [margin_cons, margin_cons, margin_swap h p, r.flip h]
    cases r.before x y <;> simp [sg] <;> omega

theorem margin_self {V : Type} (x : V) : ∀ p : List (Ranking V), margin p x x ≤ 0
  | [] => by simp [margin]
  | r :: p => by
    have := margin_self x p
    rw [margin_cons, r.irrefl]; simp [sg]; omega

theorem margin_bounds {V : Type} (x y : V) : ∀ p : List (Ranking V),
    margin p x y ≤ p.length ∧ (margin p x y - p.length) % 2 = 0
  | [] => by simp [margin]
  | r :: p => by
    have := margin_bounds x y p
    rw [margin_cons, List.length_cons]
    cases r.before x y <;> simp [sg] <;> omega

/-- The majority relation of a profile. -/
def majority {V : Type} (p : List (Ranking V)) (x y : V) : Bool := decide (0 < margin p x y)

theorem majority_tournament {V : Type} (p : List (Ranking V)) (hp : p.length % 2 = 1) :
    IsTournament (majority p) := by
  refine ⟨fun x => ?_, fun x y h => ?_⟩
  · have := margin_self x p
    simp [majority]; omega
  · have h1 := margin_swap h p
    have h2 := (margin_bounds x y p).2
    rw [Bool.eq_iff_iff]
    simp only [majority, h1, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

theorem majority_induces {V : Type} (p : List (Ranking V)) : Induces p (majority p) :=
  fun x y _ => by simp [majority]

def Ranking.reverse {V : Type} (r : Ranking V) : Ranking V where
  before x y := r.before y x
  irrefl := r.irrefl
  trans x y z h1 h2 := r.trans z y x h2 h1
  total x y h := (r.total x y h).symm

/-- Adding pairs of opposite rankings changes no margin. -/
theorem pad {V : Type} (r : Ranking V) (p : List (Ranking V)) : ∀ s, ∃ q : List (Ranking V),
    q.length = p.length + 2 * s ∧ ∀ x y, x ≠ y → margin q x y = margin p x y
  | 0 => ⟨p, by simp, fun _ _ _ => rfl⟩
  | s+1 => by
    obtain ⟨q, h1, h2⟩ := pad r p s
    refine ⟨r :: r.reverse :: q, by simp [h1]; omega, fun x y h => ?_⟩
    rw [margin_cons, margin_cons, h2 x y h]
    have := r.flip h
    simp only [Ranking.reverse, this]
    cases r.before x y <;> simp [sg] <;> omega

/-- All points of the grid. -/
def points (L : Nat) : (d : Nat) → List (Fin d → Fin L)
  | 0 => [fun i => i.elim0]
  | d+1 => (points L d).flatMap fun e => (List.finRange L).map fun a => Fin.cases a e

theorem mem_points {L : Nat} : ∀ {d} (e : Fin d → Fin L), e ∈ points L d
  | 0, e => by simp [points]; funext i; exact i.elim0
  | d+1, e => by
    simp only [points, List.mem_flatMap, List.mem_map]
    refine ⟨fun i => e i.succ, mem_points _, e 0, List.mem_finRange _, ?_⟩
    funext i
    induction i using Fin.cases <;> rfl

/-- The ranking by coordinate `i`, ties broken by position in the list of all points. -/
noncomputable def coordRanking {d L : Nat} (i : Fin d) : Ranking (Fin d → Fin L) :=
  haveI : DecidableEq (Fin d → Fin L) := fun _ _ => Classical.propDecidable _
  { before := fun x y => decide ((x i).1 < (y i).1 ∨
      ((x i).1 = (y i).1 ∧ (points L d).idxOf x < (points L d).idxOf y))
    irrefl := fun x => by simp
    trans := fun x y z h1 h2 => by
      simp only [decide_eq_true_eq] at *; omega
    total := fun x y h => by
      have : (points L d).idxOf x ≠ (points L d).idxOf y := by
        intro e
        apply h
        have h1 := List.idxOf_lt_length_of_mem (mem_points x)
        have h2 := List.idxOf_lt_length_of_mem (mem_points y)
        have g1 := List.getElem_idxOf h1
        have g2 := List.getElem_idxOf h2
        rw [← g1, ← g2]; simp only [e]
      simp only [decide_eq_true_eq]; omega }

/-- For `d = 2u+1` and any `K`: a finite tournament produced by `d` voters such that every
`K`-voter profile producing it has a duel of margin at least `d`. -/
theorem exists_forced (u K : Nat) : ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool,
    IsTournament T ∧ (∃ p : List (Ranking V), p.length = 2*u+1 ∧ Induces p T) ∧
    ∀ p : List (Ranking V), p.length = K → Induces p T →
      ∃ x y, x ≠ y ∧ ((2*u+1 : Nat) : Int) ≤ margin p x y := by
  obtain ⟨L, _, h⟩ := grid_margin u K
  let c : Fin (2*u+1) → Ranking (Fin (2*u+1) → Fin L) := coordRanking
  have hlen : (List.ofFn c).length = 2*u+1 := List.length_ofFn
  refine ⟨Fin (2*u+1) → Fin L, ⟨_, mem_points⟩, majority (List.ofFn c),
    majority_tournament _ (by omega), ⟨_, hlen, majority_induces _⟩, fun p hp hT => ?_⟩
  refine h c (fun i x y hxy => ?_) p hp (fun x y hxy => ?_)
  · have : (x i).1 < (y i).1 := hxy
    simp [c, coordRanking, this]
  · rw [← hT x y hxy]; simp [majority]

/-- More than the negation of Conjecture 3: for each odd `k ≥ 3` and each `K`, some finite tournament
produced by `k` voters is not produced by any `K` voters with all margins equal to one. The
tournament may depend on `k` and `K`. The content is for odd `K`; for even `K` all margins are even. -/
theorem no_fixed_number_suffices (k K : Nat) (hk : k % 2 = 1) (h3 : 3 ≤ k) :
    ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool, IsTournament T ∧
      Inducible k T ∧ ¬ InducibleWithMargin K 1 T := by
  obtain ⟨V, hV, T, hT, ⟨p, hp, hi⟩, hK⟩ := exists_forced (k/2) K
  refine ⟨V, hV, T, hT, ⟨p, by omega, hi⟩, ?_⟩
  rintro ⟨q, hq, hqi, hm⟩
  obtain ⟨x, y, hxy, h⟩ := hK q hq hqi
  have := hm x y hxy
  omega

/-- Conjecture 3 fails for every odd `k ≥ 3`. -/
theorem conjecture3_false (k : Nat) (hk : k % 2 = 1) (h3 : 3 ≤ k) : ¬ Conjecture3 k := by
  intro h
  obtain ⟨V, hV, T, hT, hi, hn⟩ := no_fixed_number_suffices k (k+2) hk h3
  exact hn (h V hV T hT hi)

/-- Conjecture 8.1 holds. -/
theorem conjecture81_true : Conjecture81 := by
  intro m t hm ht hmt
  obtain ⟨V, hV, T, hT, ⟨p, hp, hi⟩, hK⟩ := exists_forced ((t+1)/2) m
  refine ⟨V, hV, T, hT, ?_, ?_⟩
  · have hr : ∃ r, r ∈ p := by
      cases p with
      | nil => simp at hp
      | cons r p => exact ⟨r, List.mem_cons_self⟩
    obtain ⟨r, _⟩ := hr
    obtain ⟨q, h1, h2⟩ := pad r p ((m - (t+2))/2)
    refine ⟨q, by omega, fun x y h => ?_, fun x y h => ?_⟩
    · rw [h2 x y h]; exact hi x y h
    · rw [h2 x y h]
      have := (margin_bounds x y p).1
      omega
  · rintro ⟨q, hq, hqi, hmq⟩
    obtain ⟨x, y, hxy, h⟩ := hK q hq hqi
    have := hmq x y hxy
    omega

/-- Open problem 2 of arXiv:2609.13924: some tournament is produced by five voters, but only
with a unanimous duel. -/
theorem open_problem2 : ∃ V : Type, FiniteOptions V ∧ ∃ T : V → V → Bool, IsTournament T ∧
    Inducible 5 T ∧ ¬ InducibleWithMargin 5 3 T ∧
    ∀ p : List (Ranking V), p.length = 5 → Induces p T → ∃ x y, x ≠ y ∧ margin p x y = 5 := by
  obtain ⟨V, hV, T, hT, ⟨p, hp, hi⟩, hK⟩ := exists_forced 2 5
  refine ⟨V, hV, T, hT, ⟨p, hp, hi⟩, ?_, fun q hq hqi => ?_⟩
  · rintro ⟨q, hq, hqi, hm⟩
    obtain ⟨x, y, hxy, h⟩ := hK q hq hqi
    have := hm x y hxy
    omega
  · obtain ⟨x, y, hxy, h⟩ := hK q hq hqi
    have := (margin_bounds x y q).1
    exact ⟨x, y, hxy, by omega⟩

/-- For odd `m ≤ M`, odd `t ≤ m` and any natural number `s`: the class "`m` voters, margins at most
`t`" is contained in the class "`M` voters, margins at most `s`" exactly when `t ≤ s`. -/
theorem inclusion_iff (m M t s : Nat) (hm : m % 2 = 1) (hM : M % 2 = 1) (ht : t % 2 = 1)
    (htm : t ≤ m) (hmM : m ≤ M) :
    (∀ V : Type, FiniteOptions V → ∀ T : V → V → Bool, IsTournament T →
      InducibleWithMargin m t T → InducibleWithMargin M s T) ↔ t ≤ s := by
  constructor
  · intro h
    obtain ⟨V, hV, T, hT, ⟨p, hp, hi⟩, hK⟩ := exists_forced (t/2) M
    have hr : ∃ r, r ∈ p := by
      cases p with
      | nil => simp at hp
      | cons r p => exact ⟨r, List.mem_cons_self⟩
    obtain ⟨r, _⟩ := hr
    obtain ⟨q, h1, h2⟩ := pad r p ((m - t)/2)
    obtain ⟨q', hq', hqi, hmq⟩ := h V hV T hT ⟨q, by omega,
      fun x y hxy => by rw [h2 x y hxy]; exact hi x y hxy,
      fun x y hxy => by
        rw [h2 x y hxy]
        have := (margin_bounds x y p).1
        omega⟩
    obtain ⟨x, y, hxy, hge⟩ := hK q' hq' hqi
    have := hmq x y hxy
    omega
  · rintro hts V _ T _ ⟨p, hp, hi, hmp⟩
    have hr : ∃ r, r ∈ p := by
      cases p with
      | nil => simp at hp; omega
      | cons r p => exact ⟨r, List.mem_cons_self⟩
    obtain ⟨r, _⟩ := hr
    obtain ⟨q, h1, h2⟩ := pad r p ((M - m)/2)
    refine ⟨q, by omega, fun x y hxy => ?_, fun x y hxy => ?_⟩
    · rw [h2 x y hxy]; exact hi x y hxy
    · rw [h2 x y hxy]
      have := hmp x y hxy
      omega

end SmallCommittees

#print axioms SmallCommittees.exists_forced
#print axioms SmallCommittees.no_fixed_number_suffices
#print axioms SmallCommittees.conjecture3_false
#print axioms SmallCommittees.conjecture81_true
#print axioms SmallCommittees.open_problem2
#print axioms SmallCommittees.inclusion_iff
