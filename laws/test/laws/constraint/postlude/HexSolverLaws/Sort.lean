module

public import Lynx
public import HexSolverLaws.Intersect

set_option warningAsError true

@[expose] public section

open Lynx

/-!
`:lists.sort/2`, which `Enum.sort/2` calls with a function value, returns its
input reordered, provided the function value returns a boolean on any two of
its elements. Each merge pass takes one level of call depth.
-/

namespace HexSolverLaws

/-- Two lists have the same elements. -/
def AnyEq (a b : List Term) : Prop := ∀ x, x ∈ a ↔ x ∈ b

/-- The comparison returns a boolean on any two elements of `S`. -/
def CmpOK (f : Term) (S : Term → Prop) : Prop :=
  ∀ n x y, S x → S y → ∃ b : Bool, (DT n).pure f #[x, y] = .ok (boolT b)

macro "hs_anyb" : tactic => `(tactic| simp [List.mem_append, List.mem_cons, List.mem_reverse,
  or_assoc, or_comm, or_left_comm] at *)

macro "hs_any" : tactic => `(tactic| (intro p; hs_anyb))

theorem reverse2_cons (l m : List Term) (h : Term) :
    Erlang.lists.«reverse/2» (Term.list l) (.cons h (Term.list m)) = .ok (Term.list (l.reverse ++ h :: m)) :=
  reverse2_list l (h :: m)

theorem fmerge2 (f : Term) (S : Term → Prop) (cmp : CmpOK f S) (n : Nat) : ∀ (k : Nat) (t1 t2 m : List Term)
    (h1 h2 : Term), t1.length + t2.length ≤ k → (∀ x ∈ t1, S x) → (∀ x ∈ t2, S x) → S h1 → S h2 →
    (∃ out, Erlang.lists.«fmerge2_1/5» (DT n) (Term.list t1) h2 f (Term.list t2) (Term.list m) =
      .ok (Term.list out) ∧ AnyEq out (t1 ++ h2 :: t2 ++ m)) ∧
    (∃ out, Erlang.lists.«fmerge2_2/5» (DT n) h1 (Term.list t1) f (Term.list t2) (Term.list m) =
      .ok (Term.list out) ∧ AnyEq out (h1 :: t1 ++ t2 ++ m)) := by
  have base1 : ∀ t2 m h2, ∃ out, Erlang.lists.«fmerge2_1/5» (DT n) (Term.list []) h2 f (Term.list t2)
      (Term.list m) = .ok (Term.list out) ∧ AnyEq out ([] ++ h2 :: t2 ++ m) := fun t2 m h2 =>
    ⟨t2.reverse ++ h2 :: m, by rw [Erlang.lists.«fmerge2_1/5».eq_def]; exact reverse2_cons t2 m h2, by hs_any⟩
  have base2 : ∀ t1 m h1, ∃ out, Erlang.lists.«fmerge2_2/5» (DT n) h1 (Term.list t1) f (Term.list [])
      (Term.list m) = .ok (Term.list out) ∧ AnyEq out (h1 :: t1 ++ [] ++ m) := fun t1 m h1 =>
    ⟨t1.reverse ++ h1 :: m, by rw [Erlang.lists.«fmerge2_2/5».eq_def]; exact reverse2_cons t1 m h1, by hs_any⟩
  intro k
  induction k with
  | zero =>
    intro t1 t2 m h1 h2 hk _ _ _ _
    cases t1 <;> cases t2 <;> simp at hk
    exact ⟨base1 [] m h2, base2 [] m h1⟩
  | succ k ih =>
    intro t1 t2 m h1 h2 hk s1 s2 sh1 sh2
    constructor
    · match t1 with
      | [] => exact base1 t2 m h2
      | x :: t1' =>
        have sx := s1 x List.mem_cons_self
        have s1' : ∀ y ∈ t1', S y := fun y hy => s1 y (List.mem_cons_of_mem _ hy)
        obtain ⟨b, hb⟩ := cmp n x h2 sx sh2
        cases b
        · obtain ⟨-, out, ho, ao⟩ := ih t1' t2 (h2 :: m) x h2 (by simp at hk; omega) s1' s2 sx sh2
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«fmerge2_1/5».eq_def]
          simp only [hb]
          exact ho
        · obtain ⟨⟨out, ho, ao⟩, -⟩ := ih t1' t2 (x :: m) h1 h2 (by simp at hk; omega) s1' s2 sh1 sh2
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«fmerge2_1/5».eq_def]
          simp only [hb]
          exact ho
    · match t2 with
      | [] => exact base2 t1 m h1
      | y :: t2' =>
        have sy := s2 y List.mem_cons_self
        have s2' : ∀ z ∈ t2', S z := fun z hz => s2 z (List.mem_cons_of_mem _ hz)
        obtain ⟨b, hb⟩ := cmp n h1 y sh1 sy
        cases b
        · obtain ⟨-, out, ho, ao⟩ := ih t1 t2' (y :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«fmerge2_2/5».eq_def]
          simp only [hb]
          exact ho
        · obtain ⟨⟨out, ho, ao⟩, -⟩ := ih t1 t2' (h1 :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«fmerge2_2/5».eq_def]
          simp only [hb]
          exact ho

theorem rfmerge2 (f : Term) (S : Term → Prop) (cmp : CmpOK f S) (n : Nat) : ∀ (k : Nat) (t1 t2 m : List Term)
    (h1 h2 : Term), t1.length + t2.length ≤ k → (∀ x ∈ t1, S x) → (∀ x ∈ t2, S x) → S h1 → S h2 →
    (∃ out, Erlang.lists.«rfmerge2_1/5» (DT n) (Term.list t1) h2 f (Term.list t2) (Term.list m) =
      .ok (Term.list out) ∧ AnyEq out (t1 ++ h2 :: t2 ++ m)) ∧
    (∃ out, Erlang.lists.«rfmerge2_2/5» (DT n) h1 (Term.list t1) f (Term.list t2) (Term.list m) =
      .ok (Term.list out) ∧ AnyEq out (h1 :: t1 ++ t2 ++ m)) := by
  have base1 : ∀ t2 m h2, ∃ out, Erlang.lists.«rfmerge2_1/5» (DT n) (Term.list []) h2 f (Term.list t2)
      (Term.list m) = .ok (Term.list out) ∧ AnyEq out ([] ++ h2 :: t2 ++ m) := fun t2 m h2 =>
    ⟨t2.reverse ++ h2 :: m, by rw [Erlang.lists.«rfmerge2_1/5».eq_def]; exact reverse2_cons t2 m h2, by hs_any⟩
  have base2 : ∀ t1 m h1, ∃ out, Erlang.lists.«rfmerge2_2/5» (DT n) h1 (Term.list t1) f (Term.list [])
      (Term.list m) = .ok (Term.list out) ∧ AnyEq out (h1 :: t1 ++ [] ++ m) := fun t1 m h1 =>
    ⟨t1.reverse ++ h1 :: m, by rw [Erlang.lists.«rfmerge2_2/5».eq_def]; exact reverse2_cons t1 m h1, by hs_any⟩
  intro k
  induction k with
  | zero =>
    intro t1 t2 m h1 h2 hk _ _ _ _
    cases t1 <;> cases t2 <;> simp at hk
    exact ⟨base1 [] m h2, base2 [] m h1⟩
  | succ k ih =>
    intro t1 t2 m h1 h2 hk s1 s2 sh1 sh2
    constructor
    · match t1 with
      | [] => exact base1 t2 m h2
      | x :: t1' =>
        have sx := s1 x List.mem_cons_self
        have s1' : ∀ y ∈ t1', S y := fun y hy => s1 y (List.mem_cons_of_mem _ hy)
        obtain ⟨b, hb⟩ := cmp n x h2 sx sh2
        cases b
        · obtain ⟨⟨out, ho, ao⟩, -⟩ := ih t1' t2 (x :: m) h1 h2 (by simp at hk; omega) s1' s2 sh1 sh2
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«rfmerge2_1/5».eq_def]
          simp only [hb]
          exact ho
        · obtain ⟨-, out, ho, ao⟩ := ih t1' t2 (h2 :: m) x h2 (by simp at hk; omega) s1' s2 sx sh2
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«rfmerge2_1/5».eq_def]
          simp only [hb]
          exact ho
    · match t2 with
      | [] => exact base2 t1 m h1
      | y :: t2' =>
        have sy := s2 y List.mem_cons_self
        have s2' : ∀ z ∈ t2', S z := fun z hz => s2 z (List.mem_cons_of_mem _ hz)
        obtain ⟨b, hb⟩ := cmp n h1 y sh1 sy
        cases b
        · obtain ⟨⟨out, ho, ao⟩, -⟩ := ih t1 t2' (h1 :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«rfmerge2_2/5».eq_def]
          simp only [hb]
          exact ho
        · obtain ⟨-, out, ho, ao⟩ := ih t1 t2' (y :: m) h1 y (by simp at hk; omega) s1 s2' sh1 sy
          refine ⟨out, ?_, by intro p; rw [ao p]; hs_anyb⟩
          rw [Erlang.lists.«rfmerge2_2/5».eq_def]
          simp only [hb]
          exact ho

/-- A list of runs. -/
@[reducible] def runsT (rs : List (List Term)) : Term := Term.list (rs.map Term.list)

theorem anyEq_ne_nil {out l : List Term} (h : AnyEq out l) (hl : l ≠ []) : out ≠ [] := by
  intro e
  subst e
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl
  simpa using (h x).2 List.mem_cons_self

theorem reverse_nil_list (l : List Term) : Erlang.lists.«reverse/2» (Term.list l) .nil = .ok (Term.list l.reverse) := by
  have := reverse2_list l []
  simpa using this

/-- Each pass of `fmergel/4` and `rfmergel/4` merges pairs of runs; the
measures `3 * runs + 5 * merged` and one more bound the call depth they take. -/
theorem mergel (f : Term) (S : Term → Prop) (cmp : CmpOK f S) : ∀ (k : Nat) (rs as : List (List Term))
    (o : String), (o = "asc" ∨ o = "desc") → 1 ≤ rs.length + as.length → (∀ r ∈ rs ++ as, r ≠ []) →
    (∀ r ∈ rs ++ as, ∀ x ∈ r, S x) → ∀ n,
    (3 * rs.length + 5 * as.length ≤ k → ∃ out, Erlang.lists.«fmergel/4» (DT (n + k + 1)) (runsT rs) (runsT as) f
      (.atom o) = .ok (Term.list out) ∧ AnyEq out (rs ++ as).flatten) ∧
    (3 * rs.length + 5 * as.length + 1 ≤ k → ∃ out, Erlang.lists.«rfmergel/4» (DT (n + k + 1)) (runsT rs)
      (runsT as) f (.atom o) = .ok (Term.list out) ∧ AnyEq out (rs ++ as).flatten) := by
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
    -- A merged run of the first two runs.
    have merge : ∀ (r1 : List Term) (h2 : Term) (t2 : List Term), (∀ x ∈ r1, S x) → (∀ x ∈ h2 :: t2, S x) →
        ∃ out, Erlang.lists.«fmerge2_1/5» (DT (n + k + 1)) (Term.list r1) h2 f (Term.list t2) .nil =
          .ok (Term.list out) ∧ AnyEq out (r1 ++ h2 :: t2) := by
      intro r1 h2 t2 s1 s2
      obtain ⟨⟨out, ho, ao⟩, -⟩ := fmerge2 f S cmp (n + k + 1) _ r1 t2 [] h2 h2 (Nat.le_refl _) s1
        (fun x hx => s2 x (List.mem_cons_of_mem _ hx)) (s2 h2 List.mem_cons_self) (s2 h2 List.mem_cons_self)
      exact ⟨out, ho, by intro x; rw [ao x]; simp⟩
    have rmerge : ∀ (r1 : List Term) (h2 : Term) (t2 : List Term), (∀ x ∈ r1, S x) → (∀ x ∈ h2 :: t2, S x) →
        ∃ out, Erlang.lists.«rfmerge2_1/5» (DT (n + k + 1)) (Term.list r1) h2 f (Term.list t2) .nil =
          .ok (Term.list out) ∧ AnyEq out (r1 ++ h2 :: t2) := by
      intro r1 h2 t2 s1 s2
      obtain ⟨⟨out, ho, ao⟩, -⟩ := rfmerge2 f S cmp (n + k + 1) _ r1 t2 [] h2 h2 (Nat.le_refl _) s1
        (fun x hx => s2 x (List.mem_cons_of_mem _ hx)) (s2 h2 List.mem_cons_self) (s2 h2 List.mem_cons_self)
      exact ⟨out, ho, by intro x; rw [ao x]; simp⟩
    -- Passing a merged run to the next call.
    have next : ∀ (merged : List Term) (L : List (List Term)) (extra : List Term), AnyEq merged extra →
        extra ≠ [] → (∀ x ∈ extra, S x) → 3 * L.length + 5 * (as.length + 1) ≤ k →
        (∀ r ∈ L ++ as, r ≠ []) → (∀ r ∈ L ++ as, ∀ x ∈ r, S x) →
        (∃ out, Erlang.lists.«fmergel/4» (DT (n + k + 1)) (runsT L) (runsT (merged :: as)) f (.atom o) =
          .ok (Term.list out) ∧ AnyEq out (extra ++ (L ++ as).flatten)) ∧
        (3 * L.length + 5 * (as.length + 1) + 1 ≤ k → ∃ out, Erlang.lists.«rfmergel/4» (DT (n + k + 1)) (runsT L)
          (runsT (merged :: as)) f (.atom o) = .ok (Term.list out) ∧ AnyEq out (extra ++ (L ++ as).flatten)) := by
      intro merged L extra am en es hk' ne' sx'
      have mne := anyEq_ne_nil am en
      have ms : ∀ x ∈ merged, S x := fun x hx => es x ((am x).1 hx)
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
      refine ⟨?_, fun h => ?_⟩
      · obtain ⟨out, h1, a1⟩ := i1 (by simpa using hk')
        refine ⟨out, h1, fun x => ?_⟩
        rw [a1 x]
        have := am x
        simp only [List.flatten_append, List.flatten_cons, List.mem_append] at this ⊢
        rw [this]
        simp only [or_assoc, or_comm]
      · obtain ⟨out, h1, a1⟩ := i2 (by simpa using h)
        refine ⟨out, h1, fun x => ?_⟩
        rw [a1 x]
        have := am x
        simp only [List.flatten_append, List.flatten_cons, List.mem_append] at this ⊢
        rw [this]
        simp only [or_assoc, or_comm]
    have elems : ∀ r ∈ rs, ∀ x ∈ r, S x := fun r hr => sx r (List.mem_append_left _ hr)
    have runs : ∀ r ∈ rs, r ≠ [] := fun r hr => ne r (List.mem_append_left _ hr)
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
    have pass_f : ∀ as' : List (List Term), AnyEq (as'.flatten) (rs ++ as).flatten →
        1 ≤ as'.length → (∀ r ∈ as', r ≠ []) → (∀ r ∈ as', ∀ x ∈ r, S x) → 3 * as'.length ≤ k →
        ∃ out, Erlang.lists.«fmergel/4» (DT (n + k + 1)) (runsT as') .nil f (.atom o) = .ok (Term.list out) ∧
          AnyEq out (rs ++ as).flatten := by
      intro as' ae h1 h2 h3 hk'
      obtain ⟨out, h, a⟩ := (ih as' [] o ho (by simpa using h1) (by simpa using h2) (by simpa using h3) n).1
        (by simpa using hk')
      exact ⟨out, h, fun x => by rw [a x, ← ae x]; simp⟩
    have pass_r : ∀ as' : List (List Term), AnyEq (as'.flatten) (rs ++ as).flatten →
        1 ≤ as'.length → (∀ r ∈ as', r ≠ []) → (∀ r ∈ as', ∀ x ∈ r, S x) → 3 * as'.length + 1 ≤ k →
        ∃ out, Erlang.lists.«rfmergel/4» (DT (n + k + 1)) (runsT as') .nil f (.atom o) = .ok (Term.list out) ∧
          AnyEq out (rs ++ as).flatten := by
      intro as' ae h1 h2 h3 hk'
      obtain ⟨out, h, a⟩ := (ih as' [] o ho (by simpa using h1) (by simpa using h2) (by simpa using h3) n).2
        (by simpa using hk')
      exact ⟨out, h, fun x => by rw [a x, ← ae x]; simp⟩
    have flat : ∀ (r1 r2 : List Term) (L : List (List Term)) (out extra : List Term),
        AnyEq out (extra ++ (L ++ as).flatten) → AnyEq extra (r1 ++ r2) →
        AnyEq out (r1 :: r2 :: L ++ as).flatten := by
      intro r1 r2 L out extra a e x
      rw [a x]
      have := e x
      simp only [List.mem_append, List.flatten_append, List.flatten_cons, List.cons_append] at this ⊢
      rw [this]
      simp only [or_assoc]
    have single : ∀ r : List Term, r ∈ rs → ∀ as' : List (List Term), as' = r.reverse :: as →
        AnyEq as'.flatten (rs ++ as).flatten → (∀ r ∈ as', r ≠ []) ∧ (∀ r ∈ as', ∀ x ∈ r, S x) := by
      intro r hr as' e _
      subst e
      refine ⟨fun r' hr' => ?_, fun r' hr' => ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · simpa using runs r hr
        · exact ne r' (List.mem_append_right _ hr')
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · intro x hx; exact elems r hr x (List.mem_reverse.mp hx)
        · exact sx r' (List.mem_append_right _ hr')
    constructor
    · intro hk
      generalize DT (n + (k + 1) + 1) = D at hD ⊢
      obtain ⟨_, _, _, inner, _, _⟩ := D
      simp only at hD
      subst hD
      rw [Erlang.lists.«fmergel/4».eq_def]
      rcases rs with _ | ⟨r1, _ | ⟨r2, L⟩⟩
      · simp only [List.length_nil] at hl hk
        rcases ho with rfl | rfl <;>
        exact pass_r as (fun x => by simp) (by omega) (fun r hr => ne r (by simp [hr]))
          (fun r hr => sx r (by simp [hr])) (by omega)
      · rcases as with _ | ⟨a, as'⟩
        · exact ⟨r1, rfl, fun x => by simp⟩
        · have rs1 := single r1 List.mem_cons_self (r1.reverse :: a :: as') rfl (fun x => by simp)
          simp only [runsT, List.map_cons, List.map_nil, reverse_nil_list, bind, Except.bind]
          simp only [List.length_cons, List.length_nil] at hk
          rcases ho with rfl | rfl <;>
          exact pass_r (r1.reverse :: a :: as') (fun x => by simp) (by simp) rs1.1 rs1.2 (by simp; omega)
      · simp only [List.length_cons] at hk
        rcases ho with rfl | rfl
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r2 (by simp))
          obtain ⟨m, hm, am⟩ := merge r1 h2 t2 (elems r1 (by simp)) (elems _ (by simp))
          obtain ⟨tn, ts⟩ := tail L (fun r hr => by simp [hr])
          obtain ⟨out, ho, ao⟩ := (next m L (r1 ++ h2 :: t2) am (by simp)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact elems r1 (by simp) x hx
              · exact elems _ (by simp) x hx) (by omega) tn ts).1
          refine ⟨out, ?_, flat r1 _ L out _ ao (fun x => Iff.rfl)⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r1 (by simp))
          obtain ⟨m, hm, am⟩ := merge r2 h2 t2 (elems r2 (by simp)) (elems _ (by simp))
          obtain ⟨tn, ts⟩ := tail L (fun r hr => by simp [hr])
          obtain ⟨out, ho, ao⟩ := (next m L (r2 ++ h2 :: t2) am (by simp)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact elems r2 (by simp) x hx
              · exact elems _ (by simp) x hx) (by omega) tn ts).1
          refine ⟨out, ?_, flat _ r2 L out _ ao (fun x => by simp [or_comm, or_left_comm])⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho
    · intro hk
      generalize DT (n + (k + 1) + 1) = D at hD ⊢
      obtain ⟨_, _, _, inner, _, _⟩ := D
      simp only at hD
      subst hD
      rw [Erlang.lists.«rfmergel/4».eq_def]
      rcases rs with _ | ⟨r1, _ | ⟨r2, L⟩⟩
      · simp only [List.length_nil] at hl hk
        rcases ho with rfl | rfl <;>
        exact pass_f as (fun x => by simp) (by omega) (fun r hr => ne r (by simp [hr]))
          (fun r hr => sx r (by simp [hr])) (by omega)
      · have rs1 := single r1 List.mem_cons_self (r1.reverse :: as) rfl (fun x => by simp)
        simp only [runsT, List.map_cons, List.map_nil, reverse_nil_list, bind, Except.bind]
        simp only [List.length_cons, List.length_nil] at hk hl
        rcases ho with rfl | rfl <;>
        exact pass_f (r1.reverse :: as) (fun x => by simp) (by simp) rs1.1 rs1.2 (by simp; omega)
      · simp only [List.length_cons] at hk
        rcases ho with rfl | rfl
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r1 (by simp))
          obtain ⟨m, hm, am⟩ := rmerge r2 h2 t2 (elems r2 (by simp)) (elems _ (by simp))
          obtain ⟨tn, ts⟩ := tail L (fun r hr => by simp [hr])
          obtain ⟨out, ho, ao⟩ := (next m L (r2 ++ h2 :: t2) am (by simp)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact elems r2 (by simp) x hx
              · exact elems _ (by simp) x hx) (by omega) tn ts).2 (by omega)
          refine ⟨out, ?_, flat _ r2 L out _ ao (fun x => by simp [or_comm, or_left_comm])⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho
        · obtain ⟨h2, t2, rfl⟩ := List.exists_cons_of_ne_nil (runs r2 (by simp))
          obtain ⟨m, hm, am⟩ := rmerge r1 h2 t2 (elems r1 (by simp)) (elems _ (by simp))
          obtain ⟨tn, ts⟩ := tail L (fun r hr => by simp [hr])
          obtain ⟨out, ho, ao⟩ := (next m L (r1 ++ h2 :: t2) am (by simp)
            (fun x hx => by
              rcases List.mem_append.mp hx with hx | hx
              · exact elems r1 (by simp) x hx
              · exact elems _ (by simp) x hx) (by omega) tn ts).2 (by omega)
          refine ⟨out, ?_, flat r1 _ L out _ ao (fun x => Iff.rfl)⟩
          simp only [runsT, List.map_cons, hm, bind, Except.bind] at ho ⊢
          exact ho

theorem nil_eq_code : Erlang.erlang.«==/2» Term.nil Term.nil = .ok Term.true := by
  simp [Erlang.erlang.«==/2»]

theorem cons_eq_nil (a : Term) (t : Term) : Erlang.erlang.«==/2» (.cons a t) Term.nil = .ok Term.false := by
  simp [Erlang.erlang.«==/2»]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

/-- The split of `:lists.sort/2` into ascending and descending runs, ending in
one merge pass. -/
theorem fsplit1 (f : Term) (S : Term → Prop) (cmp : CmpOK f S) : ∀ (l : List Term) (d : Nat) (y x : Term)
    (r : List Term) (rs : List (List Term)), 3 * (rs.length + l.length) + 12 ≤ d → (∀ z ∈ l, S z) → S y → S x →
    (∀ z ∈ r, S z) → (∀ q ∈ rs, q ≠ []) → (∀ q ∈ rs, ∀ z ∈ q, S z) →
    (∃ out, Erlang.lists.«fsplit_1/6» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) = .ok (Term.list out) ∧
      AnyEq out (y :: x :: r ++ l ++ rs.flatten)) ∧
    (∀ s, S s → ∃ out, Erlang.lists.«fsplit_1_1/7» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) s =
      .ok (Term.list out) ∧ AnyEq out (s :: y :: x :: r ++ l ++ rs.flatten)) := by
  intro l
  induction l with
  | nil =>
    intro d y x r rs hd _ sy sxx sr ne sq
    have run : ∀ q ∈ (y :: x :: r) :: rs, q ≠ [] := by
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
    refine ⟨?_, fun s ss => ?_⟩
    · obtain ⟨out, h, a⟩ := (mergel f S cmp (d - 1) ((y :: x :: r) :: rs) [] "asc" (.inl rfl) (by simp)
        (by simpa using run) (by simpa using runS) 0).2 (by simp at hd ⊢; omega)
      refine ⟨out, ?_, fun w => by rw [a w]; simp⟩
      rw [Erlang.lists.«fsplit_1/6».eq_def, dd]
      exact h
    · have run' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, q ≠ [] := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact run q hq
      have runS' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, ∀ z ∈ q, S z := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · intro z hz; simp at hz; subst hz; exact ss
        · exact runS q hq
      obtain ⟨out, h, a⟩ := (mergel f S cmp (d - 1) ([s] :: (y :: x :: r) :: rs) [] "asc" (.inl rfl) (by simp)
        (by simpa using run') (by simpa using runS') 0).2 (by simp at hd ⊢; omega)
      refine ⟨out, ?_, fun w => by rw [a w]; simp⟩
      rw [Erlang.lists.«fsplit_1_1/7».eq_def, dd]
      exact h
  | cons z l ih =>
    intro d y x r rs hd sl sy sxx sr ne sq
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
    have hd'' : 3 * (((y :: x :: r) :: rs).length + l.length) + 12 ≤ d := by simp; omega
    obtain ⟨b1, hb1⟩ := cmp d y z sy sz
    obtain ⟨b2, hb2⟩ := cmp d x z sxx sz
    refine ⟨?_, fun s ss => ?_⟩
    · rw [Erlang.lists.«fsplit_1/6».eq_def]
      cases b1
      · cases b2
        · cases r with
          | nil =>
            obtain ⟨⟨out, h, a⟩, -⟩ := ih d y x [z] rs hd' sl' sy sxx (by simp [sz]) ne sq
            refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
            simp only [hb1, hb2, boolT, bind, Except.bind]
            simpa [nil_eq_code] using h
          | cons a r' =>
            obtain ⟨-, h11⟩ := ih d y x (a :: r') rs hd' sl' sy sxx sr ne sq
            obtain ⟨out, h, ao⟩ := h11 z sz
            refine ⟨out, ?_, by intro w; rw [ao w]; hs_anyb⟩
            simp only [hb1, hb2, boolT, bind, Except.bind]
            simpa [cons_eq_nil] using h
        · obtain ⟨⟨out, h, a⟩, -⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq
          refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
          simp only [hb1, hb2, boolT, bind, Except.bind]
          exact h
      · obtain ⟨⟨out, h, a⟩, -⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq
        refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
        simp only [hb1, boolT, bind, Except.bind]
        exact h
    · obtain ⟨b3, hb3⟩ := cmp d s z ss sz
      rw [Erlang.lists.«fsplit_1_1/7».eq_def]
      cases b1
      · cases b2
        · cases b3
          · obtain ⟨⟨out, h, a⟩, -⟩ := ih d s z [] ((y :: x :: r) :: rs) hd'' sl' ss sz (by simp)
              newrun.1 newrun.2
            refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
            simp only [hb1, hb2, hb3, boolT, bind, Except.bind]
            exact h
          · obtain ⟨⟨out, h, a⟩, -⟩ := ih d z s [] ((y :: x :: r) :: rs) hd'' sl' sz ss (by simp)
              newrun.1 newrun.2
            refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
            simp only [hb1, hb2, hb3, boolT, bind, Except.bind]
            exact h
        · obtain ⟨-, h11⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq
          obtain ⟨out, h, a⟩ := h11 s ss
          refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
          simp only [hb1, hb2, boolT, bind, Except.bind]
          exact h
      · obtain ⟨-, h11⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq
        obtain ⟨out, h, a⟩ := h11 s ss
        refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
        simp only [hb1, boolT, bind, Except.bind]
        exact h

/-- The split of `:lists.sort/2` when its first two elements compare `false`. -/
theorem fsplit2 (f : Term) (S : Term → Prop) (cmp : CmpOK f S) : ∀ (l : List Term) (d : Nat) (y x : Term)
    (r : List Term) (rs : List (List Term)), 3 * (rs.length + l.length) + 12 ≤ d → (∀ z ∈ l, S z) → S y → S x →
    (∀ z ∈ r, S z) → (∀ q ∈ rs, q ≠ []) → (∀ q ∈ rs, ∀ z ∈ q, S z) →
    (∃ out, Erlang.lists.«fsplit_2/6» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) = .ok (Term.list out) ∧
      AnyEq out (y :: x :: r ++ l ++ rs.flatten)) ∧
    (∀ s, S s → ∃ out, Erlang.lists.«fsplit_2_1/7» (DT d) y x f (Term.list l) (Term.list r) (runsT rs) s =
      .ok (Term.list out) ∧ AnyEq out (s :: y :: x :: r ++ l ++ rs.flatten)) := by
  intro l
  induction l with
  | nil =>
    intro d y x r rs hd _ sy sxx sr ne sq
    have run : ∀ q ∈ (y :: x :: r) :: rs, q ≠ [] := by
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
    refine ⟨?_, fun s ss => ?_⟩
    · obtain ⟨out, h, a⟩ := (mergel f S cmp (d - 1) ((y :: x :: r) :: rs) [] "desc" (.inr rfl) (by simp)
        (by simpa using run) (by simpa using runS) 0).1 (by simp at hd ⊢; omega)
      refine ⟨out, ?_, fun w => by rw [a w]; simp⟩
      rw [Erlang.lists.«fsplit_2/6».eq_def, dd]
      exact h
    · have run' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, q ≠ [] := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · simp
        · exact run q hq
      have runS' : ∀ q ∈ [s] :: (y :: x :: r) :: rs, ∀ z ∈ q, S z := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq
        · intro z hz; simp at hz; subst hz; exact ss
        · exact runS q hq
      obtain ⟨out, h, a⟩ := (mergel f S cmp (d - 1) ([s] :: (y :: x :: r) :: rs) [] "desc" (.inr rfl) (by simp)
        (by simpa using run') (by simpa using runS') 0).1 (by simp at hd ⊢; omega)
      refine ⟨out, ?_, fun w => by rw [a w]; simp⟩
      rw [Erlang.lists.«fsplit_2_1/7».eq_def, dd]
      exact h
  | cons z l ih =>
    intro d y x r rs hd sl sy sxx sr ne sq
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
    have hd'' : 3 * (((y :: x :: r) :: rs).length + l.length) + 12 ≤ d := by simp; omega
    obtain ⟨b1, hb1⟩ := cmp d y z sy sz
    obtain ⟨b2, hb2⟩ := cmp d x z sxx sz
    refine ⟨?_, fun s ss => ?_⟩
    · rw [Erlang.lists.«fsplit_2/6».eq_def]
      cases b1
      · obtain ⟨⟨out, h, a⟩, -⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq
        refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
        simp only [hb1, boolT, bind, Except.bind]
        exact h
      · cases b2
        · obtain ⟨⟨out, h, a⟩, -⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq
          refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
          simp only [hb1, hb2, boolT, bind, Except.bind]
          exact h
        · cases r with
          | nil =>
            obtain ⟨⟨out, h, a⟩, -⟩ := ih d y x [z] rs hd' sl' sy sxx (by simp [sz]) ne sq
            refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
            simp only [hb1, hb2, boolT, bind, Except.bind]
            simpa [nil_eq_code] using h
          | cons a r' =>
            obtain ⟨-, h11⟩ := ih d y x (a :: r') rs hd' sl' sy sxx sr ne sq
            obtain ⟨out, h, ao⟩ := h11 z sz
            refine ⟨out, ?_, by intro w; rw [ao w]; hs_anyb⟩
            simp only [hb1, hb2, boolT, bind, Except.bind]
            simpa [cons_eq_nil] using h
    · obtain ⟨b3, hb3⟩ := cmp d s z ss sz
      rw [Erlang.lists.«fsplit_2_1/7».eq_def]
      cases b1
      · obtain ⟨-, h11⟩ := ih d z y (x :: r) rs hd' sl' sz sy sxr ne sq
        obtain ⟨out, h, a⟩ := h11 s ss
        refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
        simp only [hb1, boolT, bind, Except.bind]
        exact h
      · cases b2
        · obtain ⟨-, h11⟩ := ih d y z (x :: r) rs hd' sl' sy sz sxr ne sq
          obtain ⟨out, h, a⟩ := h11 s ss
          refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
          simp only [hb1, hb2, boolT, bind, Except.bind]
          exact h
        · cases b3
          · obtain ⟨⟨out, h, a⟩, -⟩ := ih d z s [] ((y :: x :: r) :: rs) hd'' sl' sz ss (by simp)
              newrun.1 newrun.2
            refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
            simp only [hb1, hb2, hb3, boolT, bind, Except.bind]
            exact h
          · obtain ⟨⟨out, h, a⟩, -⟩ := ih d s z [] ((y :: x :: r) :: rs) hd'' sl' ss sz (by simp)
              newrun.1 newrun.2
            refine ⟨out, ?_, by intro w; rw [a w]; hs_anyb⟩
            simp only [hb1, hb2, hb3, boolT, bind, Except.bind]
            exact h

theorem lists_sort (f : Term) (S : Term → Prop) (cmp : CmpOK f S)
    (hf : Erlang.erlang.«is_function/2» f (.integer 2) = .ok Term.true) (l : List Term) (sl : ∀ x ∈ l, S x)
    (d : Nat) (hd : 3 * l.length + 12 ≤ d) :
    ∃ out, Erlang.lists.«sort/2» (DT d) f (Term.list l) = .ok (Term.list out) ∧ AnyEq out l := by
  match l with
  | [] => exact ⟨[], by simp [Erlang.lists.«sort/2», hf], fun _ => Iff.rfl⟩
  | [x] => exact ⟨[x], by simp [Erlang.lists.«sort/2», hf], fun _ => Iff.rfl⟩
  | x :: y :: t =>
    have sx := sl x (by simp)
    have sy := sl y (by simp)
    have st : ∀ z ∈ t, S z := fun z hz => sl z (by simp [hz])
    simp only [List.length_cons] at hd
    obtain ⟨b, hb⟩ := cmp d x y sx sy
    cases b
    · obtain ⟨⟨out, h, a⟩, -⟩ := fsplit2 f S cmp t d y x [] [] (by simp; omega) st sy sx (by simp) (by simp) (by simp)
      refine ⟨out, ?_, fun w => by rw [a w]; simp [or_left_comm]⟩
      simp only [Erlang.lists.«sort/2», hb, boolT, bind, Except.bind]
      exact h
    · obtain ⟨⟨out, h, a⟩, -⟩ := fsplit1 f S cmp t d y x [] [] (by simp; omega) st sy sx (by simp) (by simp) (by simp)
      refine ⟨out, ?_, fun w => by rw [a w]; simp [or_left_comm]⟩
      simp only [Erlang.lists.«sort/2», hb, boolT, bind, Except.bind]
      exact h

/-- The function value `union/1` sorts with. -/
@[reducible] def cmpFun : Term := .function false "Elixir.HexSolver.Constraint" "-union/1-fun-1-" 2 #[]

theorem enum_sort (S : Term → Prop) (cmp : CmpOK cmpFun S) (l : List Term) (sl : ∀ x ∈ l, S x) (d : Nat)
    (hd : 3 * l.length + 12 ≤ d) :
    ∃ out, Elixir.Enum.«sort/2» (DT d) (Term.list l) cmpFun = .ok (Term.list out) ∧ AnyEq out l := by
  obtain ⟨out, h, a⟩ := lists_sort cmpFun S cmp rfl l sl d hd
  refine ⟨out, ?_, a⟩
  have isf : Erlang.erlang.«is_function/2» cmpFun (.integer 2) = .ok Term.true := rfl
  simp [Elixir.Enum.«sort/2», is_list_list, Elixir.Enum.«to_sort_fun/1», isf, h]

end HexSolverLaws
