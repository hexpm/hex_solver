module

public import Lynx
public import Elixir.Version
public import Elixir.HexSolver.Constraints.Version

@[expose] public section

open Lynx

/-!
Lemmas about `Version` structs whose fields are integers and a pre-release term,
as the laws build them. `Version.compare/2` and `==` on such structs are both
decided by the term order on a tuple key, which `tcmp` compares.
-/

namespace HexSolverLaws

abbrev ver (ma mi pa : Int) (pre : Term) : Term :=
  .map [(.atom "pre", pre), (.atom "patch", .integer pa), (.atom "minor", .integer mi),
    (.atom "major", .integer ma), (.atom "build", .atom "nil"),
    (.atom "__struct__", .atom "Elixir.Version")]

def isNil : Term → Bool
  | .nil => true
  | _ => false

def key (ma mi pa : Int) (pre : Term) : Term :=
  .tuple #[.integer ma, .integer mi, .integer pa, .integer (if isNil pre then 1 else 0), pre]

def tcmp (a b : Term) : Ordering := Term.compare (Term.fuel a b) a b

def ordAtom : Ordering → Term
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

theorem eq_nil (p : Term) :
    Erlang.erlang.«==/2» p .nil = .ok (if isNil p then Term.true else Term.false) := by
  cases p <;> simp [Erlang.erlang.«==/2», isNil]

theorem ne_nil (p : Term) :
    Erlang.erlang.«/=/2» p .nil = .ok (if isNil p then Term.false else Term.true) := by
  cases p <;> simp [Erlang.erlang.«/=/2», isNil]

theorem version_compare (ma mi pa : Int) (p : Term) (mb nb pb : Int) (q : Term) :
    Elixir.Version.«compare/2» (ver ma mi pa p) (ver mb nb pb q) =
      .ok (ordAtom (tcmp (key ma mi pa p) (key mb nb pb q))) := by
  simp [Elixir.Version.«compare/2», Elixir.Version.«to_matchable/2», Term.getMapKeys,
    Elixir.Version.«do_compare/2», tcmp, key, Term.compare_tuple, List.compareLex_cons_cons,
    List.compareLex_nil_nil, eq_nil, ne_nil, Erlang.erlang.«>/2», Erlang.erlang.«</2»]
  cases compare ma mb <;> cases compare mi nb <;> cases compare pa pb <;>
    cases isNil p <;> cases isNil q <;> cases Term.compare (p.fuel q) p q <;> rfl

theorem isNil_of_compare_eq {p q : Term} (h : tcmp p q = .eq) : isNil p = isNil q := by
  unfold tcmp at h
  cases p <;> cases q <;> rw [Term.compare_step] at h <;> simp [Term.Compare.compareStep] at h <;> rfl

theorem key_eq_iff (ma mi pa : Int) (p : Term) (mb nb pb : Int) (q : Term) :
    tcmp (key ma mi pa p) (key mb nb pb q) = .eq ↔
      ma = mb ∧ mi = nb ∧ pa = pb ∧ tcmp p q = .eq := by
  have flag := @isNil_of_compare_eq p q
  simp only [tcmp] at flag ⊢
  simp only [key, Term.compare_tuple, List.compareLex_cons_cons, List.compareLex_nil_nil,
    Ordering.then_eq_eq, Term.compare_integers, Int.compare_eq_eq, Array.size, List.length]
  constructor
  · intro h
    simp_all
  · rintro ⟨rfl, rfl, rfl, h⟩
    simp_all

theorem version_eq (ma mi pa : Int) (p : Term) (mb nb pb : Int) (q : Term) :
    Erlang.erlang.«==/2» (ver ma mi pa p) (ver mb nb pb q) =
      .ok (if tcmp (key ma mi pa p) (key mb nb pb q) = .eq then Term.true else Term.false) := by
  simp only [key_eq_iff, Erlang.erlang.«==/2», Term.equal_eq_decide]
  by_cases h : ma = mb ∧ mi = nb ∧ pa = pb ∧ tcmp p q = .eq
  · obtain ⟨rfl, rfl, rfl, hp⟩ := h
    have same : Term.compare (Term.fuel (ver ma mi pa p) (ver ma mi pa q))
        (ver ma mi pa p) (ver ma mi pa q) = .eq := by
      apply Term.map_compare_eq_of_lookup
      intro k
      simp only [Term.mapLookup, List.find?_cons]
      repeat' split
      all_goals first
        | exact Option.Rel.none
        | exact Option.Rel.some (Term.compare_self _)
        | exact Option.Rel.some hp
        | (simp_all; done)
      all_goals done
    simp [same, hp]
  · have differ : Term.compare (Term.fuel (ver ma mi pa p) (ver mb nb pb q))
        (ver ma mi pa p) (ver mb nb pb q) ≠ .eq := by
      intro same
      apply h
      have look := fun k => Term.lookup_of_map_compare_eq _ _ same k
      have major := look (.atom "major")
      have minor := look (.atom "minor")
      have patch := look (.atom "patch")
      have pre := look (.atom "pre")
      simp only [Term.mapLookup, List.find?_cons, Term.equalExact_eq_decide,
        Term.compareExact_atoms] at major minor patch pre
      simp only [Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_false, decide_true, Option.map_some, Option.rel_some_some,
        Term.compare_integers] at major minor patch pre
      exact ⟨major, minor, patch, pre⟩
    simp [differ, h]

theorem tcmp_swap (a b : Term) : tcmp a b = (tcmp b a).swap := Term.compare_swap a b

theorem tcmp_trans (a b c : Term) : (tcmp a b).isLE → (tcmp b c).isLE → (tcmp a c).isLE :=
  Term.compare_isLE_trans

macro "hs_maps" : tactic => `(tactic| simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil,
    List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms, Std.LawfulEqOrd.compare_eq_iff_eq,
    String.reduceEq, decide_true, decide_false, Option.map_some, Option.bind_some, Option.getD_some,
    pure, Except.pure, bind, Except.bind, Option.pure_def, Option.bind_eq_bind] at *)

theorem cv_compare (ma mi pa : Int) (p : Term) (mb nb pb : Int) (q : Term) :
    Elixir.HexSolver.Constraints.Version.«compare/2» (ver ma mi pa p) (ver mb nb pb q) =
      .ok (ordAtom (tcmp (key ma mi pa p) (key mb nb pb q))) := by
  rw [Elixir.HexSolver.Constraints.Version.«compare/2».eq_def]
  hs_maps
  exact version_compare ma mi pa p mb nb pb q

theorem ver_eq_nil (a b c : Int) (p : Term) :
    Erlang.erlang.«==/2» (ver a b c p) (.atom "nil") = .ok Term.false := by
  simp [Erlang.erlang.«==/2», ver]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

theorem nil_eq_ver (a b c : Int) (p : Term) :
    Erlang.erlang.«==/2» (.atom "nil") (ver a b c p) = .ok Term.false := by
  simp [Erlang.erlang.«==/2», ver]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

theorem ver_ne_nil (a b c : Int) (p : Term) :
    Erlang.erlang.«/=/2» (ver a b c p) (.atom "nil") = .ok Term.true := by
  simp [Erlang.erlang.«/=/2», ver]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

theorem nil_ne_nil : Erlang.erlang.«/=/2» (.atom "nil") (.atom "nil") = .ok Term.false := by
  simp [Erlang.erlang.«/=/2»]

theorem nil_eq_nil : Erlang.erlang.«==/2» (.atom "nil") (.atom "nil") = .ok Term.true := by
  simp [Erlang.erlang.«==/2»]

macro "hs_vers" : tactic => `(tactic| try simp only [cv_compare, version_eq, ver_eq_nil, nil_eq_ver,
    nil_eq_nil, ver_ne_nil, nil_ne_nil] at *)

/-! ### Model -/

@[reducible] def boolT : Bool → Term
  | true => .atom "true"
  | false => .atom "false"

@[simp] theorem ordAtom_eq_lt (o : Ordering) :
    Erlang.erlang.«==/2» (ordAtom o) (.atom "lt") = .ok (boolT (o == .lt)) := by
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2»]

@[simp] theorem ordAtom_eq_eq (o : Ordering) :
    Erlang.erlang.«==/2» (ordAtom o) (.atom "eq") = .ok (boolT (o == .eq)) := by
  cases o <;> simp [ordAtom, Erlang.erlang.«==/2»]

@[simp] theorem andAlso_ok_boolT (x y : Bool) (bb : Bool) :
    Except.andAlso (.ok (boolT x)) (.ok (boolT y)) bb = .ok (boolT (x && y)) := by
  cases x <;> cases y <;> rfl

@[simp] theorem orElse_ok_boolT (x y : Bool) (bb : Bool) :
    Except.orElse (.ok (boolT x)) (.ok (boolT y)) bb = .ok (boolT (x || y)) := by
  cases x <;> cases y <;> rfl

@[simp] theorem atom_eq_atom (a b : String) :
    Erlang.erlang.«==/2» (.atom a) (.atom b) = .ok (boolT (a == b)) := by
  by_cases h : a = b
  · subst h; simp [Erlang.erlang.«==/2»]
  · have ne : (a == b) = false := by simpa using h
    simp [Erlang.erlang.«==/2», h, ne]

@[simp] theorem orElse_true (r : Except Exception Term) (bb : Bool) :
    Except.orElse (.ok (.atom "true")) r bb = .ok (.atom "true") := rfl

@[simp] theorem orElse_false (r : Except Exception Term) (bb : Bool) :
    Except.orElse (.ok (.atom "false")) r bb = r := by
  cases r <;> rfl

@[simp] theorem andAlso_true (r : Except Exception Term) (bb : Bool) :
    Except.andAlso (.ok (.atom "true")) r bb = r := by
  cases r <;> rfl

@[simp] theorem andAlso_false (r : Except Exception Term) (bb : Bool) :
    Except.andAlso (.ok (.atom "false")) r bb = .ok (.atom "false") := rfl

@[simp] theorem guard_true {α} (body next : Unit → Except Exception α) :
    Except.guard (.ok (Term.isMember (.atom "true") [.atom "false", .atom "nil"])) body next = next () := by
  simp [Term.isMember]

@[simp] theorem guard_false {α} (body next : Unit → Except Exception α) :
    Except.guard (.ok (Term.isMember (.atom "false") [.atom "false", .atom "nil"])) body next = body () := by
  simp [Term.isMember]

@[simp] theorem guard_boolT {α} (x : Bool) (body next : Unit → Except Exception α) :
    Except.guard (.ok (Term.isMember (boolT x) [.atom "false", .atom "nil"])) body next =
      if x then next () else body () := by
  cases x <;> simp [Term.isMember]

@[simp] theorem ordAtom_lt_iff (o : Ordering) : ordAtom o = .atom "lt" ↔ o = .lt := by
  cases o <;> simp [ordAtom]

@[simp] theorem ordAtom_eq_iff (o : Ordering) : ordAtom o = .atom "eq" ↔ o = .eq := by
  cases o <;> simp [ordAtom]

@[simp] theorem ordAtom_gt_iff (o : Ordering) : ordAtom o = .atom "gt" ↔ o = .gt := by
  cases o <;> simp [ordAtom]

@[simp] theorem not_boolT (x : Bool) : Erlang.erlang.«not/1» (boolT x) = .ok (boolT !x) := by
  cases x <;> rfl

@[simp] theorem boolT_true_iff (x : Bool) : boolT x = .atom "true" ↔ x = true := by
  cases x <;> simp

@[simp] theorem boolT_false_iff (x : Bool) : boolT x = .atom "false" ↔ x = false := by
  cases x <;> simp

theorem boolT_eq_boolT (x y : Bool) : Erlang.erlang.«==/2» (boolT x) (boolT y) = .ok (boolT (x == y)) := by
  cases x <;> cases y <;> simp [Erlang.erlang.«==/2»]

end HexSolverLaws
