module

public import Lynx
public import HexSolverLaws.Union

set_option warningAsError true

@[expose] public section

open Lynx

/-!
A model of `HexSolver.Constraint.from_list/1`, which normalizes each constraint
with `Range.normalize/1`, drops the empty ones and returns the empty constraint,
the one constraint left or a union of the rest. `Enum.map/2` and `Enum.reject/2`
call their function values one level of call depth down.
-/

namespace HexSolverLaws

open Elixir.HexSolverLaws.Constraints

/-- The dispatcher of the program at a call depth. -/
abbrev DT (n : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table n

/-- A union of the given pieces. -/
@[reducible] def unionL (ps : List CM) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Union"),
    (.atom "ranges", Term.list (ps.map CM.term))]

/-- Some piece allows the version. -/
def anyC (ps : List CM) (v : VS) : Bool := ps.any (allowsC · v)

theorem is_list_list (l : List Term) : Erlang.erlang.«is_list/1» (Term.list l) = .ok Term.true := by
  cases l <;> rfl

/-- The function value `allows?/2` passes to `Enum.any?/2` calls `allows?/2` one level down. -/
theorem allows_fun (n : Nat) (v h : Term) :
    (Dispatcher.ofTable Erlang.program.fun_table (n + 1)).pure
        (.function false "Elixir.HexSolver.Constraint" "-allows?/2-fun-0-" 1 #[v]) #[h] =
      Elixir.HexSolver.Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table n) h v := by
  rfl

theorem predicate_allows (n : Nat) (ps : List CM) (v : VS) :
    Elixir.Enum.«predicate_list/3» (DT (n + 1)) (Term.list (ps.map CM.term)) (.atom "false")
        (.function false "Elixir.HexSolver.Constraint" "-allows?/2-fun-0-" 1 #[v.term]) =
      .ok (boolT (anyC ps v)) := by
  induction ps with
  | nil => simp [Elixir.Enum.«predicate_list/3», anyC]
  | cons c cs ih =>
    rw [Elixir.Enum.«predicate_list/3».eq_def]
    simp only [List.map_cons, allows_fun, constraint_allows_code]
    cases h : allowsC c v <;>
      simp [anyC, h, Term.isMember, Erlang.erlang.«==/2», Erlang.erlang.«not/1»] at ih ⊢ <;>
      exact ih

open Elixir.HexSolver in
/-- `allows?/2` on a union is true when some piece allows the version. -/
theorem allows_unionL (n : Nat) (ps : List CM) (v : VS) :
    Constraint.«allows?/2» (DT (n + 1)) (unionL ps) v.term = .ok (boolT (anyC ps v)) := by
  simp only [Constraint.«allows?/2», unionL]
  hs_maps
  simp [Elixir.Enum.«any?/2», is_list_list, predicate_allows]

/-- `Enum.map/2` with a function value of arity 1 that computes `F` on terms. -/
theorem map_list {α β : Type} (D : Dispatcher) (f : Term) (ta : α → Term) (tb : β → Term) (F : α → β)
    (l : List α) (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true)
    (h : ∀ x ∈ l, D.pure f #[ta x] = .ok (tb (F x))) :
    Elixir.Enum.«map/2» D (Term.list (l.map ta)) f = .ok (Term.list ((l.map F).map tb)) := by
  have inner : Elixir.Enum.«-map/2-lists^map/1-/2» D (Term.list (l.map ta)) f =
      .ok (Term.list ((l.map F).map tb)) := by
    induction l with
    | nil =>
      rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp [hf]
    | cons x xs ih =>
      rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  simp [Elixir.Enum.«map/2», is_list_list, inner]

/-! ### `from_list/1` -/

/-- The constraints `from_list/1` normalizes: versions and ranges whose bounds
are valid versions, and the range of any version. -/
def AccOK : CM → Prop
  | .ver w => VOK w
  | .range r => r.ok
  | .any => True
  | .empty => False

/-- `Range.normalize/1` on a constraint. -/
def normC : CM → CM
  | .range r => normR r
  | .any => normR RM.unbounded
  | c => c

/-- What `from_list/1` keeps. -/
def fromLs (cs : List CM) : List CM := (cs.map normC).filter (fun c => !c.isEmpty)

/-- What `from_list/1` returns for the constraints it keeps. -/
def fromT : List CM → Term
  | [] => CM.empty.term
  | [c] => c.term
  | ps => unionL ps

theorem is_function_normalize :
    Erlang.erlang.«is_function/2» (.function true "Elixir.HexSolver.Constraints.Range" "normalize" 1 #[])
      (.integer 1) = .ok Term.true := by
  rfl

theorem unbounded_ok : RM.unbounded.ok := ⟨trivial, trivial⟩

open Elixir.HexSolver.Constraints in
theorem normalize_any_code (D : Dispatcher) :
    Range.«normalize/1» D CM.any.term = .ok (normR RM.unbounded).term := by
  have := normalize_code D RM.unbounded trivial trivial
  simp only [Range.«normalize/1»] at this ⊢
  hs_maps
  exact this

open Elixir.HexSolver.Constraints in
theorem normalize_c_code (D : Dispatcher) (c : CM) (h : AccOK c) :
    Range.«normalize/1» D c.term = .ok (normC c).term := by
  cases c with
  | ver w => simp [Range.«normalize/1», normC, Term.getMapKeys]
  | range r => exact normalize_code D r h.1 h.2
  | any => exact normalize_any_code D
  | empty => exact h.elim

open Elixir.HexSolver in
theorem empty_fun_code (c : CM) : Constraint.«-from_list/1-fun-0-/1» c.term = .ok (boolT c.isEmpty) := by
  cases c <;> simp only [Constraint.«-from_list/1-fun-0-/1»] <;> hs_maps <;> rfl

open Elixir.HexSolver in
theorem reject_code (n : Nat) (ps : List CM) :
    Elixir.Enum.«reject_list/2» (DT n) (Term.list (ps.map CM.term))
        (.function false "Elixir.HexSolver.Constraint" "-from_list/1-fun-0-" 1 #[]) =
      .ok (Term.list ((ps.filter (fun c => !c.isEmpty)).map CM.term)) := by
  induction ps with
  | nil => rfl
  | cons c cs ih =>
    rw [Elixir.Enum.«reject_list/2».eq_def]
    simp only [List.map_cons]
    rw [Erlang.program.«Elixir.HexSolver.Constraint:-from_list/1-fun-0-/1».pure, empty_fun_code]
    cases h : c.isEmpty <;> simp [ih, h, Term.isMember]

open Elixir.HexSolver in
theorem from_list_code (n : Nat) (cs : List CM) (h : ∀ c ∈ cs, AccOK c) :
    Constraint.«from_list/1» (DT (n + 1)) (Term.list (cs.map CM.term)) = .ok (fromT (fromLs cs)) := by
  have m := map_list (DT (n + 1)) _ CM.term CM.term normC cs is_function_normalize (by
    intro c hc
    rw [Erlang.program.«Elixir.HexSolver.Constraints.Range:normalize/1».pure]
    exact normalize_c_code (DT n) c (h c hc))
  simp only [Constraint.«from_list/1», m, bind, Except.bind, pure, Except.pure]
  simp only [Elixir.Enum.«reject/2», is_list_list, Term.«true», Lynx.Except.guard_ok, reject_code]
  unfold fromLs
  generalize (cs.map normC).filter (fun c => !c.isEmpty) = ps
  match ps with
  | [] => rfl
  | [c] => rfl
  | a :: b :: rest => rfl

theorem allows_normC (c : CM) (hc : AccOK c) (v : VS) (hv : VOK v) : allowsC (normC c) v = allowsC c v := by
  cases c with
  | range r => exact allows_normR r hc.1 hc.2 v hv
  | any => rw [normC, allows_normR RM.unbounded trivial trivial v hv]; rfl
  | _ => rfl

theorem anyC_fromLs (cs : List CM) (h : ∀ c ∈ cs, AccOK c) (v : VS) (hv : VOK v) :
    anyC (fromLs cs) v = anyC cs v := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ih := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hc := allows_normC c (h c List.mem_cons_self) v hv
    simp only [fromLs, List.map_cons, List.filter_cons] at ih ⊢
    cases e : (normC c).isEmpty
    · simp only [Bool.not_false, ite_true, anyC, List.any_cons] at ih ⊢
      rw [hc, ih]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, anyC, List.any_cons] at ih ⊢
      rw [ih, ← hc]
      cases nc : normC c <;> rw [nc] at e <;> simp [CM.isEmpty] at e
      simp [allowsC]

end HexSolverLaws
