module

public import Lynx
public import HexSolverLaws.Sort

set_option warningAsError true

@[expose] public section

open Lynx

/-!
`:lists.sort/2` returns a sorted list when its function value computes a total
preorder `R` on the elements. The splits make ascending or descending runs,
`fmerge2_1/5` merges two ascending runs into a descending one, `rfmerge2_1/5`
two descending runs into an ascending one, and the passes of `fmergel/4` and
`rfmergel/4` alternate between them until one ascending run is left.
-/

namespace HexSolverLaws

/-- The comparison computes `R` on any two elements of `S`. -/
def CmpRel (f : Term) (S : Term → Prop) (R : Term → Term → Bool) : Prop :=
  ∀ n x y, S x → S y → (DT n).pure f #[x, y] = .ok (boolT (R x y))

/-- `R` is a total preorder on `S`. -/
structure PreOrd (S : Term → Prop) (R : Term → Term → Bool) : Prop where
  total : ∀ x y, S x → S y → R x y = false → R y x = true
  trans : ∀ x y z, S x → S y → S z → R x y = true → R y z = true → R x z = true

/-- Each element is at most every later one. -/
def Asc (R : Term → Term → Bool) (l : List Term) : Prop := l.Pairwise (fun a b => R a b = true)

/-- Each element is at least every later one. -/
def Desc (R : Term → Term → Bool) (l : List Term) : Prop := l.Pairwise (fun a b => R b a = true)

theorem cmpRel_ok {f : Term} {S : Term → Prop} {R : Term → Term → Bool} (h : CmpRel f S R) : CmpOK f S :=
  fun n x y sx sy => ⟨R x y, h n x y sx sy⟩

theorem asc_cons (R : Term → Term → Bool) (a : Term) (l : List Term) :
    Asc R (a :: l) ↔ (∀ b ∈ l, R a b = true) ∧ Asc R l := List.pairwise_cons

theorem desc_cons (R : Term → Term → Bool) (a : Term) (l : List Term) :
    Desc R (a :: l) ↔ (∀ b ∈ l, R b a = true) ∧ Desc R l := List.pairwise_cons

theorem list_inj : ∀ {a b : List Term}, Term.list a = Term.list b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.list] at h
  | _ :: _, [], h => by simp [Term.list] at h
  | x :: a, y :: b, h => by
    simp only [Term.list, Term.cons.injEq] at h
    rw [h.1, list_inj h.2]

/-- The base of a merge: what is left of a run, reversed, onto the merged elements. -/
theorem desc_rest (R : Term → Term → Bool) (t m : List Term) (h : Term) (at' : Asc R (h :: t)) (dm : Desc R m)
    (le : ∀ a ∈ m, ∀ b ∈ h :: t, R a b = true) : Desc R (t.reverse ++ h :: m) := by
  unfold Asc Desc at *
  rw [List.pairwise_append, List.pairwise_reverse, List.pairwise_cons]
  rw [List.pairwise_cons] at at'
  refine ⟨at'.2, ⟨fun a ha => le a ha h List.mem_cons_self, dm⟩, fun a ha b hb => ?_⟩
  rw [List.mem_reverse] at ha
  rcases List.mem_cons.mp hb with rfl | hb
  · exact at'.1 a ha
  · exact le b hb a (List.mem_cons_of_mem _ ha)

theorem asc_rest (R : Term → Term → Bool) (t m : List Term) (h : Term) (dt : Desc R (h :: t)) (am : Asc R m)
    (ge : ∀ a ∈ m, ∀ b ∈ h :: t, R b a = true) : Asc R (t.reverse ++ h :: m) := by
  unfold Asc Desc at *
  rw [List.pairwise_append, List.pairwise_reverse, List.pairwise_cons]
  rw [List.pairwise_cons] at dt
  refine ⟨dt.2, ⟨fun a ha => ge a ha h List.mem_cons_self, am⟩, fun a ha b hb => ?_⟩
  rw [List.mem_reverse] at ha
  rcases List.mem_cons.mp hb with rfl | hb
  · exact dt.1 a ha
  · exact ge b hb a (List.mem_cons_of_mem _ ha)

theorem fmerge2_sorted (f : Term) (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel f S R)
    (po : PreOrd S R) (n : Nat) : ∀ (k : Nat) (t1 t2 m : List Term) (h1 h2 : Term),
    t1.length + t2.length ≤ k → (∀ x ∈ t1, S x) → (∀ x ∈ t2, S x) → S h1 → S h2 → Desc R m →
    (Asc R t1 → Asc R (h2 :: t2) → (∀ a ∈ m, ∀ b ∈ t1 ++ h2 :: t2, R a b = true) →
      ∃ out, Erlang.lists.«fmerge2_1/5» (DT n) (Term.list t1) h2 f (Term.list t2) (Term.list m) =
        .ok (Term.list out) ∧ Desc R out) ∧
    (Asc R (h1 :: t1) → Asc R t2 → (∀ a ∈ m, ∀ b ∈ h1 :: t1 ++ t2, R a b = true) →
      ∃ out, Erlang.lists.«fmerge2_2/5» (DT n) h1 (Term.list t1) f (Term.list t2) (Term.list m) =
        .ok (Term.list out) ∧ Desc R out) := by
  intro k
  induction k with
  | zero =>
    intro t1 t2 m h1 h2 hk _ _ _ _ dm
    cases t1 <;> cases t2 <;> simp at hk
    refine ⟨fun _ a2 le => ⟨[].reverse ++ h2 :: m, ?_, desc_rest R [] m h2 a2 dm (by simpa using le)⟩,
      fun a1 _ le => ⟨[].reverse ++ h1 :: m, ?_, desc_rest R [] m h1 a1 dm (by simpa using le)⟩⟩
    · rw [Erlang.lists.«fmerge2_1/5».eq_def]; exact reverse2_cons [] m h2
    · rw [Erlang.lists.«fmerge2_2/5».eq_def]; exact reverse2_cons [] m h1
  | succ k ih =>
    intro t1 t2 m h1 h2 hk s1 s2 sh1 sh2 dm
    constructor
    · intro a1 a2 le
      match t1, s1, a1, le with
      | [], _, _, le =>
        refine ⟨t2.reverse ++ h2 :: m, ?_, desc_rest R t2 m h2 a2 dm (by simpa using le)⟩
        rw [Erlang.lists.«fmerge2_1/5».eq_def]; exact reverse2_cons t2 m h2
      | x :: t1', s1, a1, le =>
        have sx := s1 x List.mem_cons_self
        have s1' : ∀ y ∈ t1', S y := fun y hy => s1 y (List.mem_cons_of_mem _ hy)
        rw [asc_cons] at a1
        have a2' := a2
        rw [asc_cons] at a2'
        have hb := cmp n x h2 sx sh2
        cases b : R x h2
        · have hx : R h2 x = true := po.total x h2 sx sh2 b
          obtain ⟨-, i2⟩ := ih t1' t2 (h2 :: m) x h2 (by simp at hk; omega) s1' s2 sx sh2
            ((desc_cons R _ _).mpr ⟨fun a ha => le a ha h2 (by simp), dm⟩)
          obtain ⟨out, ho, so⟩ := i2 ((asc_cons R _ _).mpr a1) a2'.2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
              rcases hc with rfl | hc | hc
              · exact hx
              · exact po.trans _ _ _ sh2 sx (s1' c hc) hx (a1.1 c hc)
              · exact a2'.1 c hc
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«fmerge2_1/5».eq_def]
          simp only [hb, b, boolT]
          exact ho
        · obtain ⟨i1, -⟩ := ih t1' t2 (x :: m) h1 h2 (by simp at hk; omega) s1' s2 sh1 sh2
            ((desc_cons R _ _).mpr ⟨fun a ha => le a ha x (by simp), dm⟩)
          obtain ⟨out, ho, so⟩ := i1 a1.2 a2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with hc | rfl | hc
              · exact a1.1 c hc
              · exact b
              · exact po.trans _ _ _ sx sh2 (s2 c hc) b (a2'.1 c hc)
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«fmerge2_1/5».eq_def]
          simp only [hb, b, boolT]
          exact ho
    · intro a1 a2 le
      match t2, s2, a2, le with
      | [], _, _, le =>
        refine ⟨t1.reverse ++ h1 :: m, ?_, desc_rest R t1 m h1 a1 dm (by simpa using le)⟩
        rw [Erlang.lists.«fmerge2_2/5».eq_def]; exact reverse2_cons t1 m h1
      | y :: t2', s2, a2, le =>
        have sy := s2 y List.mem_cons_self
        have s2' : ∀ z ∈ t2', S z := fun z hz => s2 z (List.mem_cons_of_mem _ hz)
        have a2' := a2
        rw [asc_cons] at a2'
        have a1' := a1
        rw [asc_cons] at a1'
        have hb := cmp n h1 y sh1 sy
        cases b : R h1 y
        · have hy : R y h1 = true := po.total h1 y sh1 sy b
          obtain ⟨-, i2⟩ := ih t1 t2' (y :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
            ((desc_cons R _ _).mpr ⟨fun a ha => le a ha y (by simp), dm⟩)
          obtain ⟨out, ho, so⟩ := i2 a1 a2'.2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
              rcases hc with rfl | hc | hc
              · exact hy
              · exact po.trans _ _ _ sy sh1 (s1 c hc) hy (a1'.1 c hc)
              · exact a2'.1 c hc
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«fmerge2_2/5».eq_def]
          simp only [hb, b, boolT]
          exact ho
        · obtain ⟨i1, -⟩ := ih t1 t2' (h1 :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
            ((desc_cons R _ _).mpr ⟨fun a ha => le a ha h1 (by simp), dm⟩)
          obtain ⟨out, ho, so⟩ := i1 a1'.2 a2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with hc | rfl | hc
              · exact a1'.1 c hc
              · exact b
              · exact po.trans _ _ _ sh1 sy (s2' c hc) b (a2'.1 c hc)
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«fmerge2_2/5».eq_def]
          simp only [hb, b, boolT]
          exact ho

theorem rfmerge2_sorted (f : Term) (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel f S R)
    (po : PreOrd S R) (n : Nat) : ∀ (k : Nat) (t1 t2 m : List Term) (h1 h2 : Term),
    t1.length + t2.length ≤ k → (∀ x ∈ t1, S x) → (∀ x ∈ t2, S x) → S h1 → S h2 → Asc R m →
    (Desc R t1 → Desc R (h2 :: t2) → (∀ a ∈ m, ∀ b ∈ t1 ++ h2 :: t2, R b a = true) →
      ∃ out, Erlang.lists.«rfmerge2_1/5» (DT n) (Term.list t1) h2 f (Term.list t2) (Term.list m) =
        .ok (Term.list out) ∧ Asc R out) ∧
    (Desc R (h1 :: t1) → Desc R t2 → (∀ a ∈ m, ∀ b ∈ h1 :: t1 ++ t2, R b a = true) →
      ∃ out, Erlang.lists.«rfmerge2_2/5» (DT n) h1 (Term.list t1) f (Term.list t2) (Term.list m) =
        .ok (Term.list out) ∧ Asc R out) := by
  intro k
  induction k with
  | zero =>
    intro t1 t2 m h1 h2 hk _ _ _ _ am
    cases t1 <;> cases t2 <;> simp at hk
    refine ⟨fun _ a2 le => ⟨[].reverse ++ h2 :: m, ?_, asc_rest R [] m h2 a2 am (by simpa using le)⟩,
      fun a1 _ le => ⟨[].reverse ++ h1 :: m, ?_, asc_rest R [] m h1 a1 am (by simpa using le)⟩⟩
    · rw [Erlang.lists.«rfmerge2_1/5».eq_def]; exact reverse2_cons [] m h2
    · rw [Erlang.lists.«rfmerge2_2/5».eq_def]; exact reverse2_cons [] m h1
  | succ k ih =>
    intro t1 t2 m h1 h2 hk s1 s2 sh1 sh2 am
    constructor
    · intro a1 a2 le
      match t1, s1, a1, le with
      | [], _, _, le =>
        refine ⟨t2.reverse ++ h2 :: m, ?_, asc_rest R t2 m h2 a2 am (by simpa using le)⟩
        rw [Erlang.lists.«rfmerge2_1/5».eq_def]; exact reverse2_cons t2 m h2
      | x :: t1', s1, a1, le =>
        have sx := s1 x List.mem_cons_self
        have s1' : ∀ y ∈ t1', S y := fun y hy => s1 y (List.mem_cons_of_mem _ hy)
        have a1' := a1
        rw [desc_cons] at a1'
        have a2' := a2
        rw [desc_cons] at a2'
        have hb := cmp n x h2 sx sh2
        cases b : R x h2
        · have hx : R h2 x = true := po.total x h2 sx sh2 b
          obtain ⟨i1, -⟩ := ih t1' t2 (x :: m) h1 h2 (by simp at hk; omega) s1' s2 sh1 sh2
            ((asc_cons R _ _).mpr ⟨fun a ha => le a ha x (by simp), am⟩)
          obtain ⟨out, ho, so⟩ := i1 a1'.2 a2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with hc | rfl | hc
              · exact a1'.1 c hc
              · exact hx
              · exact po.trans _ _ _ (s2 c hc) sh2 sx (a2'.1 c hc) hx
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«rfmerge2_1/5».eq_def]
          simp only [hb, b, boolT]
          exact ho
        · obtain ⟨-, i2⟩ := ih t1' t2 (h2 :: m) x h2 (by simp at hk; omega) s1' s2 sx sh2
            ((asc_cons R _ _).mpr ⟨fun a ha => le a ha h2 (by simp), am⟩)
          obtain ⟨out, ho, so⟩ := i2 a1 a2'.2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
              rcases hc with rfl | hc | hc
              · exact b
              · exact po.trans _ _ _ (s1' c hc) sx sh2 (a1'.1 c hc) b
              · exact a2'.1 c hc
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«rfmerge2_1/5».eq_def]
          simp only [hb, b, boolT]
          exact ho
    · intro a1 a2 le
      match t2, s2, a2, le with
      | [], _, _, le =>
        refine ⟨t1.reverse ++ h1 :: m, ?_, asc_rest R t1 m h1 a1 am (by simpa using le)⟩
        rw [Erlang.lists.«rfmerge2_2/5».eq_def]; exact reverse2_cons t1 m h1
      | y :: t2', s2, a2, le =>
        have sy := s2 y List.mem_cons_self
        have s2' : ∀ z ∈ t2', S z := fun z hz => s2 z (List.mem_cons_of_mem _ hz)
        have a2' := a2
        rw [desc_cons] at a2'
        have a1' := a1
        rw [desc_cons] at a1'
        have hb := cmp n h1 y sh1 sy
        cases b : R h1 y
        · have hy : R y h1 = true := po.total h1 y sh1 sy b
          obtain ⟨i1, -⟩ := ih t1 t2' (h1 :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
            ((asc_cons R _ _).mpr ⟨fun a ha => le a ha h1 (by simp), am⟩)
          obtain ⟨out, ho, so⟩ := i1 a1'.2 a2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with hc | rfl | hc
              · exact a1'.1 c hc
              · exact hy
              · exact po.trans _ _ _ (s2' c hc) sy sh1 (a2'.1 c hc) hy
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«rfmerge2_2/5».eq_def]
          simp only [hb, b, boolT]
          exact ho
        · obtain ⟨-, i2⟩ := ih t1 t2' (y :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
            ((asc_cons R _ _).mpr ⟨fun a ha => le a ha y (by simp), am⟩)
          obtain ⟨out, ho, so⟩ := i2 a1 a2'.2 (by
            intro a ha c hc
            rcases List.mem_cons.mp ha with rfl | ha
            · simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
              rcases hc with rfl | hc | hc
              · exact b
              · exact po.trans _ _ _ (s1 c hc) sh1 sy (a1'.1 c hc) b
              · exact a2'.1 c hc
            · exact le a ha c (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hc ⊢; rcases hc with h | h | h <;> simp [h]))
          refine ⟨out, ?_, so⟩
          rw [Erlang.lists.«rfmerge2_2/5».eq_def]
          simp only [hb, b, boolT]
          exact ho

theorem asc_reverse (R : Term → Term → Bool) (l : List Term) (h : Desc R l) : Asc R l.reverse := by
  unfold Asc Desc at *
  rw [List.pairwise_reverse]
  exact h

theorem desc_reverse (R : Term → Term → Bool) (l : List Term) (h : Asc R l) : Desc R l.reverse := by
  unfold Asc Desc at *
  rw [List.pairwise_reverse]
  exact h

/-- Each pass of `fmergel/4` and `rfmergel/4` merges pairs of runs into runs of
the other order, and the last run is ascending. -/
theorem mergel_sorted (f : Term) (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel f S R)
    (po : PreOrd S R) : ∀ (k : Nat) (rs as : List (List Term))
    (o : String), (o = "asc" ∨ o = "desc") → 1 ≤ rs.length + as.length → (∀ r ∈ rs ++ as, r ≠ []) →
    (∀ r ∈ rs ++ as, ∀ x ∈ r, S x) → ∀ n,
    (3 * rs.length + 5 * as.length ≤ k → (∀ r ∈ rs, Asc R r) → (∀ r ∈ as, Desc R r) →
      ∃ out, Erlang.lists.«fmergel/4» (DT (n + k + 1)) (runsT rs) (runsT as) f (.atom o) = .ok (Term.list out) ∧
        Asc R out) ∧
    (3 * rs.length + 5 * as.length + 1 ≤ k → (∀ r ∈ rs, Desc R r) → (∀ r ∈ as, Asc R r) →
      ∃ out, Erlang.lists.«rfmergel/4» (DT (n + k + 1)) (runsT rs) (runsT as) f (.atom o) = .ok (Term.list out) ∧
        Asc R out) := by
  intro k
  induction k with
  | zero =>
    intro rs as o _ hl _ _ n
    refine ⟨fun hk => ?_, fun hk => by omega⟩
    cases rs <;> cases as <;> simp at hl hk
  | succ k ih =>
    intro rs as o ho hl ne sx n
    have hD : (DT (n + (k + 1) + 1)).inner = some (DT (n + k + 1)) := by
      rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega]; exact ofTable_inner _ _
    have elems : ∀ r ∈ rs, ∀ x ∈ r, S x := fun r hr => sx r (List.mem_append_left _ hr)
    have runs : ∀ r ∈ rs, r ≠ [] := fun r hr => ne r (List.mem_append_left _ hr)
    -- A merged run of two runs.
    have merge : ∀ (r1 : List Term) (h2 : Term) (t2 : List Term), (∀ x ∈ r1, S x) → (∀ x ∈ h2 :: t2, S x) →
        Asc R r1 → Asc R (h2 :: t2) →
        ∃ out, Erlang.lists.«fmerge2_1/5» (DT (n + k + 1)) (Term.list r1) h2 f (Term.list t2) .nil =
          .ok (Term.list out) ∧ Desc R out := by
      intro r1 h2 t2 s1 s2 a1 a2
      exact (fmerge2_sorted f S R cmp po (n + k + 1) _ r1 t2 [] h2 h2 (Nat.le_refl _) s1
        (fun x hx => s2 x (List.mem_cons_of_mem _ hx)) (s2 h2 List.mem_cons_self) (s2 h2 List.mem_cons_self)
        List.Pairwise.nil).1 a1 a2 (by simp)
    have rmerge : ∀ (r1 : List Term) (h2 : Term) (t2 : List Term), (∀ x ∈ r1, S x) → (∀ x ∈ h2 :: t2, S x) →
        Desc R r1 → Desc R (h2 :: t2) →
        ∃ out, Erlang.lists.«rfmerge2_1/5» (DT (n + k + 1)) (Term.list r1) h2 f (Term.list t2) .nil =
          .ok (Term.list out) ∧ Asc R out := by
      intro r1 h2 t2 s1 s2 a1 a2
      exact (rfmerge2_sorted f S R cmp po (n + k + 1) _ r1 t2 [] h2 h2 (Nat.le_refl _) s1
        (fun x hx => s2 x (List.mem_cons_of_mem _ hx)) (s2 h2 List.mem_cons_self) (s2 h2 List.mem_cons_self)
        List.Pairwise.nil).1 a1 a2 (by simp)
    -- The merged run is not empty and has the elements of the runs merged.
    have merged_ok : ∀ (r1 r2 : List Term) (out : List Term) (code : Except Exception Term),
        code = .ok (Term.list out) → (∀ x ∈ r1, S x) → (∀ x ∈ r2, S x) → r2 ≠ [] →
        (∃ out', code = .ok (Term.list out') ∧ AnyEq out' (r1 ++ r2)) → out ≠ [] ∧ ∀ x ∈ out, S x := by
      intro r1 r2 out code hc s1 s2 hr ⟨out', hc', ae⟩
      rw [hc] at hc'
      cases list_inj (Except.ok.inj hc')
      refine ⟨anyEq_ne_nil ae (by simp [hr]), fun x hx => ?_⟩
      rcases List.mem_append.mp ((ae x).1 hx) with hx | hx
      · exact s1 x hx
      · exact s2 x hx
    -- Passing a merged run to the next call.
    have next : ∀ (merged : List Term) (L : List (List Term)), merged ≠ [] → (∀ x ∈ merged, S x) →
        3 * L.length + 5 * (as.length + 1) ≤ k → (∀ r ∈ L ++ as, r ≠ []) → (∀ r ∈ L ++ as, ∀ x ∈ r, S x) →
        ((∀ r ∈ L, Asc R r) → Desc R merged → (∀ r ∈ as, Desc R r) →
          ∃ out, Erlang.lists.«fmergel/4» (DT (n + k + 1)) (runsT L) (runsT (merged :: as)) f (.atom o) =
            .ok (Term.list out) ∧ Asc R out) ∧
        (3 * L.length + 5 * (as.length + 1) + 1 ≤ k → (∀ r ∈ L, Desc R r) → Asc R merged → (∀ r ∈ as, Asc R r) →
          ∃ out, Erlang.lists.«rfmergel/4» (DT (n + k + 1)) (runsT L) (runsT (merged :: as)) f (.atom o) =
            .ok (Term.list out) ∧ Asc R out) := by
      intro merged L mne ms hk' ne' sx'
      have ne'' : ∀ r ∈ L ++ merged :: as, r ≠ [] := by
        intro r hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact ne' r (List.mem_append_left _ hr)
        · exact mne
        · exact ne' r (List.mem_append_right _ hr)
      have sx'' : ∀ r ∈ L ++ merged :: as, ∀ x ∈ r, S x := by
        intro r hr
        simp only [List.mem_append, List.mem_cons] at hr
        rcases hr with hr | rfl | hr
        · exact sx' r (List.mem_append_left _ hr)
        · exact ms
        · exact sx' r (List.mem_append_right _ hr)
      obtain ⟨i1, i2⟩ := ih L (merged :: as) o ho (by simp only [List.length_cons]; omega) ne'' sx'' n
      refine ⟨fun aL dm aas => i1 (by simpa using hk') aL (fun r hr => ?_), fun h dL am aas => i2 (by simpa using h) dL
        (fun r hr => ?_)⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact dm
        · exact aas r hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact am
        · exact aas r hr
    have tail : ∀ L : List (List Term), (∀ r ∈ L, r ∈ rs) → (∀ r ∈ L ++ as, r ≠ []) ∧ ∀ r ∈ L ++ as, ∀ x ∈ r, S x :=
      fun L hL => ⟨fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact runs r (hL r hr)
          · exact ne r (List.mem_append_right _ hr),
        fun r hr => by
          rcases List.mem_append.mp hr with hr | hr
          · exact elems r (hL r hr)
          · exact sx r (List.mem_append_right _ hr)⟩
    -- The calls that start the next pass.
    have pass_f : ∀ as' : List (List Term), 1 ≤ as'.length → (∀ r ∈ as', r ≠ []) → (∀ r ∈ as', ∀ x ∈ r, S x) →
        3 * as'.length ≤ k → (∀ r ∈ as', Asc R r) →
        ∃ out, Erlang.lists.«fmergel/4» (DT (n + k + 1)) (runsT as') .nil f (.atom o) = .ok (Term.list out) ∧
          Asc R out := by
      intro as' h1 h2 h3 hk' ha
      exact (ih as' [] o ho (by simpa using h1) (by simpa using h2) (by simpa using h3) n).1
        (by simpa using hk') ha (by simp)
    have pass_r : ∀ as' : List (List Term), 1 ≤ as'.length → (∀ r ∈ as', r ≠ []) → (∀ r ∈ as', ∀ x ∈ r, S x) →
        3 * as'.length + 1 ≤ k → (∀ r ∈ as', Desc R r) →
        ∃ out, Erlang.lists.«rfmergel/4» (DT (n + k + 1)) (runsT as') .nil f (.atom o) = .ok (Term.list out) ∧
          Asc R out := by
      intro as' h1 h2 h3 hk' hd
      exact (ih as' [] o ho (by simpa using h1) (by simpa using h2) (by simpa using h3) n).2
        (by simpa using hk') hd (by simp)
    have single : ∀ r : List Term, r ∈ rs → (∀ r' ∈ r.reverse :: as, r' ≠ []) ∧
        (∀ r' ∈ r.reverse :: as, ∀ x ∈ r', S x) := by
      intro r hr
      refine ⟨fun r' hr' => ?_, fun r' hr' => ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · simpa using runs r hr
        · exact ne r' (List.mem_append_right _ hr')
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · intro x hx; exact elems r hr x (List.mem_reverse.mp hx)
        · exact sx r' (List.mem_append_right _ hr')
    constructor
    · intro hk aR dA
      generalize DT (n + (k + 1) + 1) = D at hD ⊢
      obtain ⟨_, _, _, inner, _, _⟩ := D
      simp only at hD
      subst hD
      rw [Erlang.lists.«fmergel/4».eq_def]
      rcases rs with _ | ⟨r1, _ | ⟨r2, L⟩⟩
      · simp only [List.length_nil] at hl hk
        rcases ho with rfl | rfl <;>
        exact pass_r as (by omega) (fun r hr => ne r (by simp [hr])) (fun r hr => sx r (by simp [hr])) (by omega) dA
      · rcases as with _ | ⟨a, as'⟩
        · exact ⟨r1, rfl, aR r1 List.mem_cons_self⟩
        · have rs1 := single r1 List.mem_cons_self
          simp only [runsT, List.map_cons, List.map_nil, reverse_nil_list, bind, Except.bind]
          simp only [List.length_cons, List.length_nil] at hk
          rcases ho with rfl | rfl <;>
          exact pass_r (r1.reverse :: a :: as') (by simp) rs1.1 rs1.2 (by simp; omega) (fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact desc_reverse R r1 (aR r1 List.mem_cons_self)
            · exact dA r hr)
      · simp only [List.length_cons] at hk
        obtain ⟨tn, ts⟩ := tail L (fun r hr => by simp [hr])
        have aL : ∀ r ∈ L, Asc R r := fun r hr => aR r (by simp [hr])
        rcases ho with rfl | rfl
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r2 (by simp))
          obtain ⟨m, hm, dm⟩ := merge r1 h2 t2 (elems r1 (by simp)) (elems _ (by simp)) (aR r1 (by simp))
            (aR _ (by simp))
          obtain ⟨mne, ms⟩ := merged_ok r1 (h2 :: t2) m _ hm (elems r1 (by simp)) (elems _ (by simp)) (by simp)
            (by
              obtain ⟨⟨out, ho, ao⟩, -⟩ := fmerge2 f S (cmpRel_ok cmp) (n + k + 1) _ r1 t2 [] h2 h2 (Nat.le_refl _)
                (elems r1 (by simp)) (fun x hx => elems (h2 :: t2) (by simp) x (List.mem_cons_of_mem _ hx))
                (elems (h2 :: t2) (by simp) h2 List.mem_cons_self) (elems (h2 :: t2) (by simp) h2 List.mem_cons_self)
              exact ⟨out, ho, fun x => by rw [ao x]; simp⟩)
          obtain ⟨out, ho, ao⟩ := (next m L mne ms (by omega) tn ts).1 aL dm dA
          refine ⟨out, ?_, ao⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r1 (by simp))
          obtain ⟨m, hm, dm⟩ := merge r2 h2 t2 (elems r2 (by simp)) (elems _ (by simp)) (aR r2 (by simp))
            (aR _ (by simp))
          obtain ⟨mne, ms⟩ := merged_ok r2 (h2 :: t2) m _ hm (elems r2 (by simp)) (elems _ (by simp)) (by simp)
            (by
              obtain ⟨⟨out, ho, ao⟩, -⟩ := fmerge2 f S (cmpRel_ok cmp) (n + k + 1) _ r2 t2 [] h2 h2 (Nat.le_refl _)
                (elems r2 (by simp)) (fun x hx => elems (h2 :: t2) (by simp) x (List.mem_cons_of_mem _ hx))
                (elems (h2 :: t2) (by simp) h2 List.mem_cons_self) (elems (h2 :: t2) (by simp) h2 List.mem_cons_self)
              exact ⟨out, ho, fun x => by rw [ao x]; simp⟩)
          obtain ⟨out, ho, ao⟩ := (next m L mne ms (by omega) tn ts).1 aL dm dA
          refine ⟨out, ?_, ao⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho
    · intro hk dR aA
      generalize DT (n + (k + 1) + 1) = D at hD ⊢
      obtain ⟨_, _, _, inner, _, _⟩ := D
      simp only at hD
      subst hD
      rw [Erlang.lists.«rfmergel/4».eq_def]
      rcases rs with _ | ⟨r1, _ | ⟨r2, L⟩⟩
      · simp only [List.length_nil] at hl hk
        rcases ho with rfl | rfl <;>
        exact pass_f as (by omega) (fun r hr => ne r (by simp [hr])) (fun r hr => sx r (by simp [hr])) (by omega) aA
      · have rs1 := single r1 List.mem_cons_self
        simp only [runsT, List.map_cons, List.map_nil, reverse_nil_list, bind, Except.bind]
        simp only [List.length_cons, List.length_nil] at hk hl
        rcases ho with rfl | rfl <;>
        exact pass_f (r1.reverse :: as) (by simp) rs1.1 rs1.2 (by simp; omega) (fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact asc_reverse R r1 (dR r1 List.mem_cons_self)
          · exact aA r hr)
      · simp only [List.length_cons] at hk
        obtain ⟨tn, ts⟩ := tail L (fun r hr => by simp [hr])
        have dL : ∀ r ∈ L, Desc R r := fun r hr => dR r (by simp [hr])
        rcases ho with rfl | rfl
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r1 (by simp))
          obtain ⟨m, hm, am⟩ := rmerge r2 h2 t2 (elems r2 (by simp)) (elems _ (by simp)) (dR r2 (by simp))
            (dR _ (by simp))
          obtain ⟨mne, ms⟩ := merged_ok r2 (h2 :: t2) m _ hm (elems r2 (by simp)) (elems _ (by simp)) (by simp)
            (by
              obtain ⟨⟨out, ho, ao⟩, -⟩ := rfmerge2 f S (cmpRel_ok cmp) (n + k + 1) _ r2 t2 [] h2 h2 (Nat.le_refl _)
                (elems r2 (by simp)) (fun x hx => elems (h2 :: t2) (by simp) x (List.mem_cons_of_mem _ hx))
                (elems (h2 :: t2) (by simp) h2 List.mem_cons_self) (elems (h2 :: t2) (by simp) h2 List.mem_cons_self)
              exact ⟨out, ho, fun x => by rw [ao x]; simp⟩)
          obtain ⟨out, ho, ao⟩ := (next m L mne ms (by omega) tn ts).2 (by omega) dL am aA
          refine ⟨out, ?_, ao⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r2 (by simp))
          obtain ⟨m, hm, am⟩ := rmerge r1 h2 t2 (elems r1 (by simp)) (elems _ (by simp)) (dR r1 (by simp))
            (dR _ (by simp))
          obtain ⟨mne, ms⟩ := merged_ok r1 (h2 :: t2) m _ hm (elems r1 (by simp)) (elems _ (by simp)) (by simp)
            (by
              obtain ⟨⟨out, ho, ao⟩, -⟩ := rfmerge2 f S (cmpRel_ok cmp) (n + k + 1) _ r1 t2 [] h2 h2 (Nat.le_refl _)
                (elems r1 (by simp)) (fun x hx => elems (h2 :: t2) (by simp) x (List.mem_cons_of_mem _ hx))
                (elems (h2 :: t2) (by simp) h2 List.mem_cons_self) (elems (h2 :: t2) (by simp) h2 List.mem_cons_self)
              exact ⟨out, ho, fun x => by rw [ao x]; simp⟩)
          obtain ⟨out, ho, ao⟩ := (next m L mne ms (by omega) tn ts).2 (by omega) dL am aA
          refine ⟨out, ?_, ao⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho

/-- The split of `:lists.sort/2` into descending runs is sorted after the merges. -/
theorem fsplit1_sorted (f : Term) (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel f S R)
    (po : PreOrd S R) : ∀ (l : List Term) (d : Nat) (y x : Term)
    (r : List Term) (rs : List (List Term)), 3 * (rs.length + l.length) + 12 ≤ d → (∀ z ∈ l, S z) → S y → S x →
    (∀ z ∈ r, S z) → (∀ q ∈ rs, q ≠ []) → (∀ q ∈ rs, ∀ z ∈ q, S z) → Desc R (y :: x :: r) →
    (∀ q ∈ rs, Desc R q) →
    (∃ out, Erlang.lists.«fsplit_1/6» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) = .ok (Term.list out) ∧
      Asc R out) ∧
    (∀ s, S s → ∃ out, Erlang.lists.«fsplit_1_1/7» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) s =
      .ok (Term.list out) ∧ Asc R out) := by
  intro l
  induction l with
  | nil =>
    intro d y x r rs hd _ sy sxx sr ne sq run runs
    have run' : ∀ q ∈ (y :: x :: r) :: rs, q ≠ [] := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact ne q hq
    have runS : ∀ q ∈ (y :: x :: r) :: rs, ∀ z ∈ q, S z := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact sy
        · exact sxx
        · exact sr z hz
      · exact sq q hq
    have dd : d = 0 + (d - 1) + 1 := by omega
    have ord : ∀ q ∈ (y :: x :: r) :: rs, Desc R q := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact run
      · exact runs q hq
    refine ⟨?_, fun s ss => ?_⟩
    · obtain ⟨out, h, a⟩ := (mergel_sorted f S R cmp po (d - 1) ((y :: x :: r) :: rs) [] "asc" (.inl rfl) (by simp)
        (by simpa using run') (by simpa using runS) 0).2 (by simp at hd ⊢; omega) ord (by simp)
      refine ⟨out, ?_, a⟩
      rw [Erlang.lists.«fsplit_1/6».eq_def, dd]
      exact h
    · have run'' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, q ≠ [] := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact run' q hq
      have runS' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, ∀ z ∈ q, S z := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · intro z hz; simp at hz; subst hz; exact ss
        · exact runS q hq
      have ord' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, Desc R q := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · simp [Desc]
        · exact ord q hq
      obtain ⟨out, h, a⟩ := (mergel_sorted f S R cmp po (d - 1) ([s] :: (y :: x :: r) :: rs) [] "asc" (.inl rfl) (by simp)
        (by simpa using run'') (by simpa using runS') 0).2 (by simp at hd ⊢; omega) ord' (by simp)
      refine ⟨out, ?_, a⟩
      rw [Erlang.lists.«fsplit_1_1/7».eq_def, dd]
      exact h
  | cons z l ih =>
    intro d y x r rs hd sl sy sxx sr ne sq run runs
    have sz := sl z List.mem_cons_self
    have sl' : ∀ w ∈ l, S w := fun w hw => sl w (List.mem_cons_of_mem _ hw)
    simp only [List.length_cons] at hd
    have hd' : 3 * (rs.length + l.length) + 12 ≤ d := by omega
    have sxr : ∀ w ∈ x :: r, S w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact sxx
      · exact sr w hw
    have newrun : (∀ q ∈ (y :: x :: r) :: rs, q ≠ []) ∧ ∀ q ∈ (y :: x :: r) :: rs, ∀ w ∈ q, S w := by
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact ne q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · exact sy
          · exact sxx
          · exact sr w hw
        · exact sq q hq
    have newruns : ∀ q ∈ (y :: x :: r) :: rs, Desc R q := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact run
      · exact runs q hq
    have hd'' : 3 * (((y :: x :: r) :: rs).length + l.length) + 12 ≤ d := by simp; omega
    -- The run with its elements in order.
    have rr := run
    simp only [Desc, List.pairwise_cons, List.mem_cons] at rr
    obtain ⟨ry, rx, rr⟩ := rr
    have hb1 := cmp d y z sy sz
    have hb2 := cmp d x z sxx sz
    -- In the run, `y` is at least `x`, which is at least the rest.
    have xr : ∀ w ∈ r, R w y = true := fun w hw => ry w (.inr hw)
    have xy : R x y = true := ry x (.inl rfl)
    refine ⟨?_, fun s ss => ?_⟩
    · rw [Erlang.lists.«fsplit_1/6».eq_def]
      cases b1 : R y z
      · have zy := po.total y z sy sz b1
        cases b2 : R x z
        · have zx := po.total x z sxx sz b2
          cases r with
          | nil =>
            obtain ⟨⟨out, h, a⟩, -⟩ := ih d y x [z] rs hd' sl' sy sxx (by simp [sz]) ne sq (by
              simp only [Desc, List.pairwise_cons, List.mem_cons, or_false, forall_eq_or_imp,
                forall_eq, List.not_mem_nil, false_implies, implies_true, and_true, List.Pairwise.nil]
              exact ⟨⟨xy, zy⟩, zx⟩) runs
            refine ⟨out, ?_, a⟩
            simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
            simpa [nil_eq_code] using h
          | cons a r' =>
            obtain ⟨-, h11⟩ := ih d y x (a :: r') rs hd' sl' sy sxx sr ne sq run runs
            obtain ⟨out, h, ao⟩ := h11 z sz
            refine ⟨out, ?_, ao⟩
            simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
            simpa [cons_eq_nil] using h
        · obtain ⟨⟨out, h, a⟩, -⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq (by
            simp only [Desc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨⟨zy, xy, xr⟩, ⟨b2, fun w hw => po.trans _ _ _ (sr w hw) sxx sz (rx w hw) b2⟩, rx, rr⟩) runs
          refine ⟨out, ?_, a⟩
          simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
          exact h
      · obtain ⟨⟨out, h, a⟩, -⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq (by
          simp only [Desc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨b1, po.trans _ _ _ sxx sy sz xy b1, fun w hw => po.trans _ _ _ (sr w hw) sy sz (xr w hw) b1⟩,
            ⟨xy, xr⟩, rx, rr⟩) runs
        refine ⟨out, ?_, a⟩
        simp only [hb1, b1, boolT, bind, Except.bind]
        exact h
    · have hb3 := cmp d s z ss sz
      rw [Erlang.lists.«fsplit_1_1/7».eq_def]
      cases b1 : R y z
      · have zy := po.total y z sy sz b1
        cases b2 : R x z
        · cases b3 : R s z
          · have zs := po.total s z ss sz b3
            obtain ⟨⟨out, h, a⟩, -⟩ := ih d s z [] ((y :: x :: r) :: rs) hd'' sl' ss sz (by simp)
              newrun.1 newrun.2 (by simp [Desc, zs]) newruns
            refine ⟨out, ?_, a⟩
            simp only [hb1, hb2, hb3, b1, b2, b3, boolT, bind, Except.bind]
            exact h
          · obtain ⟨⟨out, h, a⟩, -⟩ := ih d z s [] ((y :: x :: r) :: rs) hd'' sl' sz ss (by simp)
              newrun.1 newrun.2 (by simp [Desc, b3]) newruns
            refine ⟨out, ?_, a⟩
            simp only [hb1, hb2, hb3, b1, b2, b3, boolT, bind, Except.bind]
            exact h
        · obtain ⟨-, h11⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq (by
            simp only [Desc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨⟨zy, xy, xr⟩, ⟨b2, fun w hw => po.trans _ _ _ (sr w hw) sxx sz (rx w hw) b2⟩, rx, rr⟩) runs
          obtain ⟨out, h, a⟩ := h11 s ss
          refine ⟨out, ?_, a⟩
          simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
          exact h
      · obtain ⟨-, h11⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq (by
          simp only [Desc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨b1, po.trans _ _ _ sxx sy sz xy b1, fun w hw => po.trans _ _ _ (sr w hw) sy sz (xr w hw) b1⟩,
            ⟨xy, xr⟩, rx, rr⟩) runs
        obtain ⟨out, h, a⟩ := h11 s ss
        refine ⟨out, ?_, a⟩
        simp only [hb1, b1, boolT, bind, Except.bind]
        exact h

/-- The split of `:lists.sort/2` into ascending runs is sorted after the merges. -/
theorem fsplit2_sorted (f : Term) (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel f S R)
    (po : PreOrd S R) : ∀ (l : List Term) (d : Nat) (y x : Term)
    (r : List Term) (rs : List (List Term)), 3 * (rs.length + l.length) + 12 ≤ d → (∀ z ∈ l, S z) → S y → S x →
    (∀ z ∈ r, S z) → (∀ q ∈ rs, q ≠ []) → (∀ q ∈ rs, ∀ z ∈ q, S z) → Asc R (y :: x :: r) →
    (∀ q ∈ rs, Asc R q) →
    (∃ out, Erlang.lists.«fsplit_2/6» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) = .ok (Term.list out) ∧
      Asc R out) ∧
    (∀ s, S s → ∃ out, Erlang.lists.«fsplit_2_1/7» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) s =
      .ok (Term.list out) ∧ Asc R out) := by
  intro l
  induction l with
  | nil =>
    intro d y x r rs hd _ sy sxx sr ne sq run runs
    have run' : ∀ q ∈ (y :: x :: r) :: rs, q ≠ [] := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · simp
      · exact ne q hq
    have runS : ∀ q ∈ (y :: x :: r) :: rs, ∀ z ∈ q, S z := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact sy
        · exact sxx
        · exact sr z hz
      · exact sq q hq
    have dd : d = 0 + (d - 1) + 1 := by omega
    have ord : ∀ q ∈ (y :: x :: r) :: rs, Asc R q := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact run
      · exact runs q hq
    refine ⟨?_, fun s ss => ?_⟩
    · obtain ⟨out, h, a⟩ := (mergel_sorted f S R cmp po (d - 1) ((y :: x :: r) :: rs) [] "desc" (.inr rfl) (by simp)
        (by simpa using run') (by simpa using runS) 0).1 (by simp at hd ⊢; omega) ord (by simp)
      refine ⟨out, ?_, a⟩
      rw [Erlang.lists.«fsplit_2/6».eq_def, dd]
      exact h
    · have run'' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, q ≠ [] := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact run' q hq
      have runS' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, ∀ z ∈ q, S z := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · intro z hz; simp at hz; subst hz; exact ss
        · exact runS q hq
      have ord' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, Asc R q := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · simp [Asc]
        · exact ord q hq
      obtain ⟨out, h, a⟩ := (mergel_sorted f S R cmp po (d - 1) ([s] :: (y :: x :: r) :: rs) [] "desc" (.inr rfl) (by simp)
        (by simpa using run'') (by simpa using runS') 0).1 (by simp at hd ⊢; omega) ord' (by simp)
      refine ⟨out, ?_, a⟩
      rw [Erlang.lists.«fsplit_2_1/7».eq_def, dd]
      exact h
  | cons z l ih =>
    intro d y x r rs hd sl sy sxx sr ne sq run runs
    have sz := sl z List.mem_cons_self
    have sl' : ∀ w ∈ l, S w := fun w hw => sl w (List.mem_cons_of_mem _ hw)
    simp only [List.length_cons] at hd
    have hd' : 3 * (rs.length + l.length) + 12 ≤ d := by omega
    have sxr : ∀ w ∈ x :: r, S w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact sxx
      · exact sr w hw
    have newrun : (∀ q ∈ (y :: x :: r) :: rs, q ≠ []) ∧ ∀ q ∈ (y :: x :: r) :: rs, ∀ w ∈ q, S w := by
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact ne q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · exact sy
          · exact sxx
          · exact sr w hw
        · exact sq q hq
    have newruns : ∀ q ∈ (y :: x :: r) :: rs, Asc R q := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact run
      · exact runs q hq
    have hd'' : 3 * (((y :: x :: r) :: rs).length + l.length) + 12 ≤ d := by simp; omega
    -- The run with its elements in order.
    have rr := run
    simp only [Asc, List.pairwise_cons, List.mem_cons] at rr
    obtain ⟨ry, rx, rr⟩ := rr
    have hb1 := cmp d y z sy sz
    have hb2 := cmp d x z sxx sz
    -- In the run, `y` is at most `x`, which is at most the rest.
    have yr : ∀ w ∈ r, R y w = true := fun w hw => ry w (.inr hw)
    have yx : R y x = true := ry x (.inl rfl)
    refine ⟨?_, fun s ss => ?_⟩
    · rw [Erlang.lists.«fsplit_2/6».eq_def]
      cases b1 : R y z
      · have zy := po.total y z sy sz b1
        obtain ⟨⟨out, h, a⟩, -⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq (by
          simp only [Asc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨zy, po.trans _ _ _ sz sy sxx zy yx, fun w hw => po.trans _ _ _ sz sy (sr w hw) zy (yr w hw)⟩,
            ⟨yx, yr⟩, rx, rr⟩) runs
        refine ⟨out, ?_, a⟩
        simp only [hb1, b1, boolT, bind, Except.bind]
        exact h
      · cases b2 : R x z
        · have zx := po.total x z sxx sz b2
          obtain ⟨⟨out, h, a⟩, -⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq (by
            simp only [Asc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨⟨b1, yx, yr⟩, ⟨zx, fun w hw => po.trans _ _ _ sz sxx (sr w hw) zx (rx w hw)⟩, rx, rr⟩) runs
          refine ⟨out, ?_, a⟩
          simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
          exact h
        · cases r with
          | nil =>
            obtain ⟨⟨out, h, a⟩, -⟩ := ih d y x [z] rs hd' sl' sy sxx (by simp [sz]) ne sq (by
              simp only [Asc, List.pairwise_cons, List.mem_cons, or_false, forall_eq_or_imp,
                forall_eq, List.not_mem_nil, false_implies, implies_true, and_true, List.Pairwise.nil]
              exact ⟨⟨yx, b1⟩, b2⟩) runs
            refine ⟨out, ?_, a⟩
            simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
            simpa [nil_eq_code] using h
          | cons a r' =>
            obtain ⟨-, h11⟩ := ih d y x (a :: r') rs hd' sl' sy sxx sr ne sq run runs
            obtain ⟨out, h, ao⟩ := h11 z sz
            refine ⟨out, ?_, ao⟩
            simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
            simpa [cons_eq_nil] using h
    · have hb3 := cmp d s z ss sz
      rw [Erlang.lists.«fsplit_2_1/7».eq_def]
      cases b1 : R y z
      · have zy := po.total y z sy sz b1
        obtain ⟨-, h11⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq (by
          simp only [Asc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
          exact ⟨⟨zy, po.trans _ _ _ sz sy sxx zy yx, fun w hw => po.trans _ _ _ sz sy (sr w hw) zy (yr w hw)⟩,
            ⟨yx, yr⟩, rx, rr⟩) runs
        obtain ⟨out, h, a⟩ := h11 s ss
        refine ⟨out, ?_, a⟩
        simp only [hb1, b1, boolT, bind, Except.bind]
        exact h
      · cases b2 : R x z
        · have zx := po.total x z sxx sz b2
          obtain ⟨-, h11⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq (by
            simp only [Asc, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨⟨b1, yx, yr⟩, ⟨zx, fun w hw => po.trans _ _ _ sz sxx (sr w hw) zx (rx w hw)⟩, rx, rr⟩) runs
          obtain ⟨out, h, a⟩ := h11 s ss
          refine ⟨out, ?_, a⟩
          simp only [hb1, hb2, b1, b2, boolT, bind, Except.bind]
          exact h
        · cases b3 : R s z
          · have zs := po.total s z ss sz b3
            obtain ⟨⟨out, h, a⟩, -⟩ := ih d z s [] ((y :: x :: r) :: rs) hd'' sl' sz ss (by simp)
              newrun.1 newrun.2 (by simp [Asc, zs]) newruns
            refine ⟨out, ?_, a⟩
            simp only [hb1, hb2, hb3, b1, b2, b3, boolT, bind, Except.bind]
            exact h
          · obtain ⟨⟨out, h, a⟩, -⟩ := ih d s z [] ((y :: x :: r) :: rs) hd'' sl' ss sz (by simp)
              newrun.1 newrun.2 (by simp [Asc, b3]) newruns
            refine ⟨out, ?_, a⟩
            simp only [hb1, hb2, hb3, b1, b2, b3, boolT, bind, Except.bind]
            exact h

theorem lists_sort_sorted (f : Term) (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel f S R)
    (po : PreOrd S R) (hf : Erlang.erlang.«is_function/2» f (.integer 2) = .ok Term.true) (l : List Term)
    (sl : ∀ x ∈ l, S x) (d : Nat) (hd : 3 * l.length + 12 ≤ d) :
    ∃ out, Erlang.lists.«sort/2» (DT d) f (Term.list l) = .ok (Term.list out) ∧ Asc R out := by
  match l with
  | [] => exact ⟨[], by simp [Erlang.lists.«sort/2», hf], List.Pairwise.nil⟩
  | [x] => exact ⟨[x], by simp [Erlang.lists.«sort/2», hf], by simp [Asc]⟩
  | x :: y :: t =>
    have sx := sl x (by simp)
    have sy := sl y (by simp)
    have st : ∀ z ∈ t, S z := fun z hz => sl z (by simp [hz])
    simp only [List.length_cons] at hd
    have hb := cmp d x y sx sy
    cases b : R x y
    · have yx := po.total x y sx sy b
      obtain ⟨⟨out, h, a⟩, -⟩ := fsplit2_sorted f S R cmp po t d y x [] [] (by simp; omega) st sy sx (by simp)
        (by simp) (by simp) (by simp [Asc, yx]) (by simp)
      refine ⟨out, ?_, a⟩
      simp only [Erlang.lists.«sort/2», hb, b, boolT, bind, Except.bind]
      exact h
    · obtain ⟨⟨out, h, a⟩, -⟩ := fsplit1_sorted f S R cmp po t d y x [] [] (by simp; omega) st sy sx (by simp)
        (by simp) (by simp) (by simp [Desc, b]) (by simp)
      refine ⟨out, ?_, a⟩
      simp only [Erlang.lists.«sort/2», hb, b, boolT, bind, Except.bind]
      exact h

/-- `Enum.sort/2` with the function value of `union/1` returns its input
reordered and sorted. -/
theorem enum_sort_sorted (S : Term → Prop) (R : Term → Term → Bool) (cmp : CmpRel cmpFun S R) (po : PreOrd S R)
    (l : List Term) (sl : ∀ x ∈ l, S x) (d : Nat) (hd : 3 * l.length + 12 ≤ d) :
    ∃ out, Elixir.Enum.«sort/2» (DT d) (Term.list l) cmpFun = .ok (Term.list out) ∧ AnyEq out l ∧ Asc R out := by
  obtain ⟨out, h, a⟩ := enum_sort S (cmpRel_ok cmp) l sl d hd
  obtain ⟨out', h', s'⟩ := lists_sort_sorted cmpFun S R cmp po rfl l sl d hd
  have isf : Erlang.erlang.«is_function/2» cmpFun (.integer 2) = .ok Term.true := rfl
  have e : Elixir.Enum.«sort/2» (DT d) (Term.list l) cmpFun = .ok (Term.list out') := by
    simp [Elixir.Enum.«sort/2», is_list_list, Elixir.Enum.«to_sort_fun/1», isf, h']
  rw [h] at e
  cases list_inj (Except.ok.inj e)
  exact ⟨out, h, a, s'⟩

end HexSolverLaws
