module

public import Lynx
public import HexSolverLaws.CompareAll
public import Elixir.HexSolver.Term
public import Elixir.HexSolver.TermLawsTest

set_option warningAsError true

@[expose] public section

open Lynx

/-!
A model of the `HexSolver.Term` structs the laws build and the functions
return. `term/1` builds a struct from `{repo, constraint, positive, optional}`,
which `TI.tm` models; `TI.abs` models the struct `Term.absent_term/1` builds.
`TR` models what `intersect/2` and `difference/2` return and `Rel` what
`relation/3` returns. Each `*_code` lemma shows a translated function computes
its model, and `TI.allows` and `TR.allows` are `term_allows?/2` on the model.
The laws follow from the models and the shared lemmas about the constraints.
-/

-- A proof splits into cases that share one simp set, and each case uses part of it.
set_option linter.unusedSimpArgs false

namespace HexSolverLaws

open Elixir.HexSolverLaws.Constraints Elixir.HexSolver.TermLawsTest

/-- The name the laws give the package. -/
@[reducible] def fooT : Term := .bitstring ⟨#[102, 111, 111]⟩ 0 (Term.Bitstring.valid_aligned _)

/-- A package range struct with the key order `term/1` builds it with. -/
def prT (r c : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.PackageRange"), (.atom "repo", r),
    (.atom "name", fooT), (.atom "constraint", c)]

/-- A term struct with the key order `term/1` builds it with. -/
def tmT (r c : Term) (p o : Bool) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Term"), (.atom "package_range", prT r c),
    (.atom "positive", boolT p), (.atom "optional", boolT o)]

/-- The package range of `term(:absent)`. -/
def absPrT : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.PackageRange"), (.atom "constraint", CM.any.term),
    (.atom "name", fooT), (.atom "repo", .atom "any")]

/-- `term(:absent)`, and its inverse when `p` is true. -/
def absInT (p : Bool) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Term"), (.atom "optional", .atom "false"),
    (.atom "package_range", absPrT), (.atom "positive", boolT p)]

/-- What happens to the package: it's absent, or a version is selected from a repo. -/
inductive Out where
  | absent
  | sel (s : Term) (v : VS)

/-- The tuple `version/1` builds a version from. -/
@[reducible] def VS.tup (v : VS) : Term := .tuple #[.integer v.1, .integer v.2.1, .integer v.2.2.1, v.2.2.2]

@[reducible] def Out.term : Out → Term
  | .absent => .atom "absent"
  | .sel s v => .tuple #[s, v.tup]

/-- The versions of the outcomes `outcome?/1` accepts. -/
def Out.ok : Out → Prop
  | .absent => True
  | .sel _ v => VOK v

def teqB (x y : Term) : Bool := decide (teq x y)

/-- A term of the laws. -/
inductive TI where
  | tm (r : Term) (g : GM) (p o : Bool)
  | abs (p : Bool)

@[reducible] def TI.term : TI → Term
  | .tm r g p o => tmT r g.term p o
  | .abs p => absInT p

def TI.inv : TI → TI
  | .tm r g p o => .tm r g (!p) o
  | .abs p => .abs (!p)

/-- The outcomes a term allows, as `term_allows?/2` defines them. -/
def TI.allows : TI → Out → Bool
  | .tm _ _ p o, .absent => p == o
  | .tm r g p _, .sel s v => p == ((teqB r (.atom "any") || teqB r s) && allowsG g v)
  | .abs p, .absent => p == false
  | .abs p, .sel _ _ => p == true

/-! ### Inputs -/

theorem bool_of {v : Term} (h : Erlang.erlang.«is_boolean/1» v = .ok Term.true) : ∃ b, v = boolT b := by
  rcases bool_spec h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

theorem term_spec {D : Dispatcher} {t : Term} (h : «term?/1» D t = .ok Term.true) :
    ∃ r c g p o, t = .tuple #[r, c, boolT p, boolT o] ∧ «constraint/1» c = .ok g.term ∧ ValidG g ∧
      «repo?/1» r = .ok Term.true := by
  rw [«term?/1».eq_def] at h
  split at h
  · simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨hr, hc⟩, hp⟩, ho⟩ := h
    obtain ⟨g, hg, vg⟩ := constraint_spec hc
    obtain ⟨p, rfl⟩ := bool_of hp
    obtain ⟨o, rfl⟩ := bool_of ho
    exact ⟨_, _, g, p, o, rfl, hg, vg, hr⟩
  · simp at h

theorem term_code (r c : Term) (g : GM) (p o : Bool) (hc : «constraint/1» c = .ok g.term) :
    «term/1» (.tuple #[r, c, boolT p, boolT o]) = .ok (TI.tm r g p o).term := by
  simp only [«term/1», hc, bind, Except.bind, pure, Except.pure, TI.term, tmT, prT]

theorem term_absent_code : «term/1» (.atom "absent") = .ok (TI.abs false).term := by
  simp only [«term/1», Elixir.HexSolver.Term.«absent_term/1», Elixir.HexSolver.Constraint.«any/0»]
  hs_maps
  simp [Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Term.mapPut, TI.term, absInT, absPrT]

theorem inverse_code (t : TI) : Elixir.HexSolver.Term.«inverse/1» t.term = .ok t.inv.term := by
  cases t with
  | tm r g p o =>
    cases p <;> simp [Elixir.HexSolver.Term.«inverse/1», Term.getMapKeys, TI.inv, Erlang.erlang.«not/1»,
      Erlang.maps.«update/3», Term.mapPut, tmT]
  | abs p =>
    cases p <;> simp [Elixir.HexSolver.Term.«inverse/1», Term.getMapKeys, TI.inv, Erlang.erlang.«not/1»,
      Erlang.maps.«update/3», Term.mapPut, absInT]

theorem out_spec {o : Term} (h : «outcome?/1» o = .ok Term.true) :
    ∃ out : Out, o = out.term ∧ out.ok ∧ ∀ s v, out = .sel s v → «repo?/1» s = .ok Term.true := by
  rw [«outcome?/1».eq_def] at h
  split at h
  · exact ⟨.absent, rfl, trivial, fun _ _ e => by cases e⟩
  · simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨hr, hv⟩ := h
    obtain ⟨w, rfl, hw⟩ := version_ok hv
    exact ⟨.sel _ w, rfl, hw, fun s v e => by cases e; exact hr⟩
  · simp at h

theorem eq_bool (x y : Term) : Erlang.erlang.«==/2» x y = .ok (boolT (teqB x y)) := by
  rw [eq_code]; unfold teqB
  cases h : decide (teq x y)
  · have : ¬teq x y := by simpa using h
    simp [this]
  · have : teq x y := by simpa using h
    simp [this]

theorem teqB_atom (x : Term) (a : String) : teqB x (.atom a) = true ↔ x = .atom a := by
  simp [teqB, teq]

@[simp] theorem teqB_self (x : Term) : teqB x x = true := by
  simp [teqB, teq]

@[simp] theorem teqB_boolT_false (p : Bool) : teqB (boolT p) (.atom "false") = !p := by
  cases p <;> simp [teqB, teq, boolT]

theorem version_tup (v : VS) : «version/1» v.tup = .ok v.term := rfl

theorem boolT_teqB (x y : Bool) : teqB (boolT x) (boolT y) = (x == y) := by
  cases x <;> cases y <;> decide

theorem tallows_code (n : Nat) (t : TI) (out : Out) :
    «term_allows?/2» (DT (n + 1)) t.term out.term = .ok (boolT (t.allows out)) := by
  cases t with
  | tm r g p o =>
    cases out with
    | absent =>
      simp only [«term_allows?/2», TI.term, Out.term, tmT, prT, absInT, absPrT]
      hs_maps
      simp [eq_bool, boolT_teqB, TI.allows]
    | sel s v =>
      simp only [«term_allows?/2», TI.term, Out.term, tmT, prT, absInT, absPrT]
      hs_maps
      simp only [eq_bool, version_tup, bind, Except.bind, allowsG_code, orElse_ok_boolT, andAlso_ok_boolT,
        boolT_teqB, TI.allows]
  | abs p =>
    cases out with
    | absent =>
      simp only [«term_allows?/2», TI.term, Out.term, tmT, prT, absInT, absPrT]
      hs_maps
      simp only [eq_bool, teqB_boolT_false, TI.allows]
      cases p <;> rfl
    | sel s v =>
      simp only [«term_allows?/2», TI.term, Out.term, tmT, prT, absInT, absPrT]
      hs_maps
      simp only [eq_bool, version_tup, bind, Except.bind, teqB_self, Bool.true_or]
      rw [constraint_allows_code]
      simp only [TI.allows]
      cases p <;> cases teqB (Term.atom "any") s <;> rfl

/-- A term of the laws, `term(:absent)` or a tuple `term?/1` accepts. -/
theorem input_spec {D : Dispatcher} {t : Term}
    (h : Except.orElse (Erlang.erlang.«==/2» t (.atom "absent")) («term?/1» D t) = .ok (.atom "true")) :
    ∃ i : TI, «term/1» t = .ok i.term := by
  rw [eq_bool] at h
  cases e : teqB t (.atom "absent")
  · simp only [e, boolT] at h
    obtain ⟨r, c, g, p, o, rfl, hc, -, -⟩ := term_spec (D := D) (by simpa [Except.orElse] using h)
    exact ⟨.tm r g p o, term_code r c g p o hc⟩
  · exact ⟨.abs false, by rw [(teqB_atom _ _).mp e]; exact term_absent_code⟩

theorem inv_allows (i : TI) (out : Out) : i.inv.allows out = !(i.allows out) := by
  cases i with
  | tm r g p o => cases out <;> cases p <;> simp [TI.inv, TI.allows]
  | abs p => cases out <;> cases p <;> simp [TI.inv, TI.allows]

theorem inv_inv (i : TI) : i.inv.inv = i := by
  cases i <;> simp [TI.inv]

theorem inverse_allows (term outcome : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «inverse_allows:requires/2» Erlang.program.fun_table depth term outcome = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «inverse_allows:ensures/2» Erlang.program.fun_table depth term outcome = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «inverse_allows:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨ht, ho⟩ := requires
  obtain ⟨i, hi⟩ := input_spec ht
  obtain ⟨out, rfl, -, -⟩ := out_spec ho
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «inverse_allows:ensures/2», hi, inverse_code, tallows_code, bind, Except.bind,
    not_boolT, inv_allows, eq_bool, teqB_self]
  rfl

theorem inverse_twice (term : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «inverse_twice:requires/1» Erlang.program.fun_table depth term = .ok Term.true) :
    «inverse_twice:ensures/1» term = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «inverse_twice:requires/1»] at requires
  obtain ⟨i, hi⟩ := input_spec requires
  simp only [«inverse_twice:ensures/1», hi, inverse_code, inv_inv, bind, Except.bind, eq_bool, teqB_self]
  rfl

/-! ### Repos -/

/-- The repos `repo?/1` accepts: `nil` or a binary. -/
def RepoOK (r : Term) : Prop := r = .atom "nil" ∨ ∃ b l h, r = .bitstring b l h

theorem repo_spec {r : Term} (h : «repo?/1» r = .ok Term.true) : RepoOK r := by
  simp only [«repo?/1», eq_bool] at h
  cases e : teqB r (.atom "nil")
  · rw [e] at h
    cases r <;> simp [Except.orElse, boolT, Erlang.erlang.«is_binary/1»] at h
    exact .inr ⟨_, _, _, rfl⟩
  · exact .inl ((teqB_atom _ _).mp e)

theorem teq_pair (r r' x : Term) (e : teq r r') : teq (.tuple #[r, x]) (.tuple #[r', x]) := by
  unfold teq at *
  rw [Term.compare_tuple]
  simp [List.compareLex, e]

/-- Skips the clauses of a match whose patterns its value doesn't match. -/
macro "hs_skip" : tactic => `(tactic| repeat (split; (rename_i heq; simp [fooT] at heq)))

theorem compat_code (r r' c c' : Term) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r') (e : teq r r') :
    Elixir.HexSolver.Term.«compatible_package?/2» (tmT r c p o) (tmT r' c' p' o') = .ok Term.true := by
  have t := teq_pair r r' fooT e
  rcases hr with rfl | ⟨b, l, h, rfl⟩ <;> rcases hr' with rfl | ⟨b', l', h', rfl⟩ <;>
    simp only [Elixir.HexSolver.Term.«compatible_package?/2», tmT, prT] <;> hs_maps <;> hs_skip <;>
    simp [eq_bool, teqB, t] <;> exact t

/-! ### `intersect/2` -/

/-- `union/2` on two constraints: a valid constraint of the versions either allows. -/
theorem union_full (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«union/2» (DT (n + K)) a.term b.term = .ok g.term ∧
      ValidO g ∧ ∀ v, VOK v → allowsG g v = (allowsG a v || allowsG b v) := by
  obtain ⟨K1, h1⟩ := union_gm a b ha hb
  obtain ⟨K2, h2⟩ := union_valid_gm a b ha hb
  refine ⟨K1 + K2, fun n => ?_⟩
  obtain ⟨g1, c1, s1⟩ := h1 (n + K2)
  obtain ⟨g2, c2, v2⟩ := h2 (n + K1)
  rw [show n + K2 + K1 = n + (K1 + K2) by omega] at c1
  rw [show n + K1 + K2 = n + (K1 + K2) by omega] at c2
  rw [c1] at c2
  have e : g1.term = g2.term := Except.ok.inj c2
  exact ⟨g2, by rw [← e]; exact c1, v2, fun v hv => by rw [← term_allows g1 g2 e v, s1 v hv]⟩

/-- What `intersect/2` and `difference/2` return. -/
inductive TR where
  | none
  | tm (r : Term) (g : GM) (p o : Bool)
  | gone (r : Term)

/-- The struct `absent_term/1` builds from a term `term/1` builds, with the repo `r`. -/
def goneT (r : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Term"), (.atom "optional", .atom "false"),
    (.atom "package_range", prT r CM.any.term), (.atom "positive", .atom "false")]

@[reducible] def TR.term : TR → Term
  | .none => .atom "nil"
  | .tm r g p o => tmT r g.term p o
  | .gone r => goneT r

def TR.allows : TR → Out → Bool
  | .none, _ => false
  | .tm r g p o, out => (TI.tm r g p o).allows out
  | .gone _, .absent => true
  | .gone r, .sel s _ => !(teqB r (.atom "any") || teqB r s)

theorem tallowsR_code (n : Nat) (t : TR) (out : Out) :
    «term_allows?/2» (DT (n + 1)) t.term out.term = .ok (boolT (t.allows out)) := by
  match t with
  | .none => rfl
  | .tm r g p o => exact tallows_code n (.tm r g p o) out
  | .gone r =>
    cases out with
    | absent =>
      simp only [«term_allows?/2», TR.term, Out.term, goneT, prT]
      hs_maps
      rfl
    | sel s v =>
      simp only [«term_allows?/2», TR.term, Out.term, goneT, prT]
      hs_maps
      simp only [eq_bool, version_tup, bind, Except.bind]
      rw [constraint_allows_code]
      simp only [TR.allows, allowsC]
      cases teqB r (.atom "any") <;> cases teqB r s <;> rfl

section
variable (r c : Term) (p o : Bool)

@[simp] theorem tm_struct : Term.getMapKeys [.atom "__struct__"] (tmT r c p o) = [.atom "Elixir.HexSolver.Term"] := by
  simp [Term.getMapKeys, tmT]
@[simp] theorem tm_positive : Term.getMapKeys [.atom "positive"] (tmT r c p o) = [boolT p] := by
  simp [Term.getMapKeys, tmT]
@[simp] theorem tm_optional : Term.getMapKeys [.atom "optional"] (tmT r c p o) = [boolT o] := by
  simp [Term.getMapKeys, tmT]
@[simp] theorem tm_range : Term.getMapKeys [.atom "package_range"] (tmT r c p o) = [prT r c] := by
  simp [Term.getMapKeys, tmT]
@[simp] theorem tm_map_get_optional : Erlang.erlang.«map_get/2» (.atom "optional") (tmT r c p o) = .ok (boolT o) := by
  simp [Erlang.erlang.«map_get/2», tmT]
@[simp] theorem tm_constraint : Elixir.HexSolver.Term.«constraint/1» (tmT r c p o) = .ok c := by
  simp only [Elixir.HexSolver.Term.«constraint/1», tmT, prT]
  hs_maps
@[simp] theorem pr_is_map : Erlang.erlang.«is_map/1» (prT r c) = .ok Term.true := rfl
@[simp] theorem pr_update_constraint (c' : Term) :
    Erlang.maps.«update/3» (.atom "constraint") c' (prT r c) = .ok (prT r c') := by
  simp [Erlang.maps.«update/3», Term.mapPut, prT]
@[simp] theorem pr_update_repo (r' : Term) :
    Erlang.maps.«update/3» (.atom "repo") r' (prT r c) = .ok (prT r' c) := by
  simp [Erlang.maps.«update/3», Term.mapPut, prT]

end

@[simp] theorem isMember_boolT (b : Bool) :
    (boolT b).isMember [.atom "false", .atom "nil"] = boolT !b := by
  cases b <;> simp [Term.isMember, boolT]

theorem ne_bool (x y : Term) : Erlang.erlang.«/=/2» x y = .ok (boolT !(teqB x y)) := by
  unfold teqB
  cases h : decide (teq x y)
  · have : ¬teq x y := by simpa using h
    simp [Erlang.erlang.«/=/2», this]
  · have : teq x y := by simpa using h
    simp [Erlang.erlang.«/=/2», this]

theorem absent_code (r c : Term) (p o : Bool) :
    Elixir.HexSolver.Term.«absent_term/1» (tmT r c p o) = .ok (goneT (.atom "any")) := by
  simp only [Elixir.HexSolver.Term.«absent_term/1», Elixir.HexSolver.Constraint.«any/0», tm_range]
  simp [pr_update_repo, pr_update_constraint, goneT]

theorem net_empty (t z : Term) :
    Elixir.HexSolver.Term.«non_empty_term/4» t CM.empty.term z (.atom "true") = .ok (.atom "nil") := by
  simp [Elixir.HexSolver.Term.«non_empty_term/4», Term.getMapKeys]

theorem net_code (r c : Term) (p o : Bool) (g : GM) (q z : Bool) (h : q = false ∨ isE g = false) :
    Elixir.HexSolver.Term.«non_empty_term/4» (tmT r c p o) g.term (boolT z) (boolT q) = .ok (tmT r g.term q z) := by
  simp only [Elixir.HexSolver.Term.«non_empty_term/4», tm_range]
  cases q with
  | false => simp [tmT]
  | true =>
    have e : isE g = false := by simpa using h
    obtain ⟨s, hs, k⟩ := isE_keys g e
    simp only [boolT, k]
    split
    · rename_i heq; simp at heq; exact absurd heq.symm (Ne.symm hs)
    · simp [tmT]

/-- What `intersect/2` returns for two terms on the same repo, given the
difference of each constraint and the other, their intersection, and their union. -/
def interR (r : Term) (p o p' o' : Bool) (g1 g2 g3 g4 : GM) : TR :=
  if p != p' then
    let g := if p then g1 else g2
    let oP := if p then o else o'
    if isE g then (if oP then .gone (.atom "any") else .none) else .tm r g true oP
  else if p then
    if isE g3 then (if o && o' then .gone (.atom "any") else .none) else .tm r g3 true (o && o')
  else .tm r g4 false (o || o')

theorem keys_isE (g : GM) (h : Term.getMapKeys [.atom "__struct__"] g.term = [.atom "Elixir.HexSolver.Constraints.Empty"]) :
    isE g = true := by
  cases e : isE g
  · obtain ⟨s, hs, k⟩ := isE_keys g e
    rw [k] at h
    simp at h
    exact absurd h hs
  · rfl

theorem keys_not (g : GM) (h : Term.getMapKeys [.atom "__struct__"] g.term = [.atom "Elixir.HexSolver.Constraints.Empty"] → False) :
    isE g = false := by
  cases e : isE g
  · rfl
  · rw [isE_one e] at h; exact absurd rfl h

@[simp] theorem exact_true (b : Bool) : Erlang.erlang.«=:=/2» (boolT b) (.atom "true") = .ok (boolT b) := by
  cases b <;> rfl

@[simp] theorem teqB_atoms (a b : String) : teqB (.atom a) (.atom b) = (a == b) := by
  simp only [teqB, teq, Term.compare_atoms]
  rw [Bool.eq_iff_iff]; simp

theorem net_true (r c : Term) (p o : Bool) (g : GM) (z : Bool) (h : isE g = false) :
    Elixir.HexSolver.Term.«non_empty_term/4» (tmT r c p o) g.term (boolT z) (.atom "true") = .ok (tmT r g.term true z) :=
  net_code r c p o g true z (.inr h)

theorem net_false (r c : Term) (p o : Bool) (g : GM) (z : Bool) :
    Elixir.HexSolver.Term.«non_empty_term/4» (tmT r c p o) g.term (boolT z) (.atom "false") = .ok (tmT r g.term false z) :=
  net_code r c p o g false z (.inl rfl)

theorem tintersect_code (r r' : Term) (a b : GM) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r') (e : teq r r')
    (D : Dispatcher) (g1 g2 g3 g4 : GM)
    (h1 : Elixir.HexSolver.Constraint.«difference/2» D a.term b.term = .ok g1.term)
    (h2 : Elixir.HexSolver.Constraint.«difference/2» D b.term a.term = .ok g2.term)
    (h3 : Elixir.HexSolver.Constraint.«intersect/2» D a.term b.term = .ok g3.term)
    (h4 : Elixir.HexSolver.Constraint.«union/2» D a.term b.term = .ok g4.term) :
    Elixir.HexSolver.Term.«intersect/2» D (tmT r a.term p o) (tmT r' b.term p' o') =
      .ok (interR r p o p' o' g1 g2 g3 g4).term := by
  simp only [Elixir.HexSolver.Term.«intersect/2», compat_code r r' a.term b.term p o p' o' hr hr' e,
    tm_struct, tm_positive, tm_optional, ne_bool, boolT_teqB, isMember_boolT, Except.guard_eq, tm_constraint,
    bind, Except.bind, pure, Except.pure]
  cases p <;> cases p' <;> simp [Term.isMember, Except.tryWith, h1, h2, h3, h4, interR]
  · simp [net_false, TR.term, Erlang.erlang.«not/1», boolT]
  all_goals
    split
    · rename_i heq
      rw [isE_one (keys_isE _ heq)]
      cases o <;> cases o' <;> simp [absent_code, isE, TR.term] <;> exact net_empty _ _
    · rename_i hne
      have eg := keys_not _ hne
      simp [net_true _ _ _ _ _ _ eg, eg, TR.term]

theorem teqB_congr {r r' : Term} (e : teq r r') (x : Term) : teqB r x = teqB r' x := by
  unfold teqB
  exact decide_eq_decide.mpr (teq_congr e)

theorem empty_allows (g : GM) (h : isE g = true) (v : VS) : allowsG g v = false := by
  rw [isE_one h]; rfl

theorem gone_none_sel (c : Prop) [Decidable c] (s : Term) (v : VS) :
    (if c then TR.gone (.atom "any") else TR.none).allows (.sel s v) = false := by
  split <;> simp [TR.allows]

/-- The result of `intersect/2` allows the selections both terms allow. -/
theorem inter_sel (r r' : Term) (e : teq r r') (a b g1 g2 g3 g4 : GM) (p o p' o' : Bool)
    (s1 : ∀ v, VOK v → allowsG g1 v = (allowsG a v && !allowsG b v))
    (s2 : ∀ v, VOK v → allowsG g2 v = (allowsG b v && !allowsG a v))
    (s3 : ∀ v, VOK v → allowsG g3 v = (allowsG a v && allowsG b v))
    (s4 : ∀ v, VOK v → allowsG g4 v = (allowsG a v || allowsG b v)) (s : Term) (v : VS) (hv : VOK v) :
    (interR r p o p' o' g1 g2 g3 g4).allows (.sel s v) =
      ((TI.tm r a p o).allows (.sel s v) && (TI.tm r' b p' o').allows (.sel s v)) := by
  have e1 : isE g1 = true → (allowsG a v && !allowsG b v) = false := fun h => by rw [← s1 v hv]; exact empty_allows g1 h v
  have e2 : isE g2 = true → (allowsG b v && !allowsG a v) = false := fun h => by rw [← s2 v hv]; exact empty_allows g2 h v
  have e3 : isE g3 = true → (allowsG a v && allowsG b v) = false := fun h => by rw [← s3 v hv]; exact empty_allows g3 h v
  have q1 := s1 v hv
  have q2 := s2 v hv
  have q3 := s3 v hv
  have q4 := s4 v hv
  clear s1 s2 s3 s4
  simp only [TI.allows]
  rw [← teqB_congr e (.atom "any"), ← teqB_congr e s]
  revert e1 e2 e3
  cases p <;> cases p' <;> cases h1 : isE g1 <;> cases h2 : isE g2 <;> cases h3 : isE g3 <;>
    simp only [interR, h1, h2, h3, bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, ite_true, ite_false] <;>
    (try simp only [gone_none_sel]) <;>
    simp [TR.allows, TI.allows, q1, q2, q3, q4] <;>
    cases allowsG a v <;> cases allowsG b v <;> cases teqB r (.atom "any") <;> cases teqB r s <;> simp

/-- The result of `intersect/2` allows the package to be absent when both terms
do, and only then unless one term is optional and positive and the other
optional and negative. -/
theorem inter_absent (r : Term) (a b g1 g2 g3 g4 : GM) (p o p' o' : Bool) :
    ((TI.tm r a p o).allows .absent && (TI.tm r b p' o').allows .absent →
      (interR r p o p' o' g1 g2 g3 g4).allows .absent) ∧
    (¬(o = true ∧ o' = true ∧ p ≠ p') →
      (interR r p o p' o' g1 g2 g3 g4).allows .absent =
        ((TI.tm r a p o).allows .absent && (TI.tm r b p' o').allows .absent)) := by
  cases p <;> cases p' <;> cases o <;> cases o' <;> cases h1 : isE g1 <;> cases h2 : isE g2 <;>
    cases h3 : isE g3 <;> simp [interR, h1, h2, h3, TR.allows, TI.allows]

theorem inter_sem (r r' : Term) (e : teq r r') (a b g1 g2 g3 g4 : GM) (p o p' o' : Bool)
    (s1 : ∀ v, VOK v → allowsG g1 v = (allowsG a v && !allowsG b v))
    (s2 : ∀ v, VOK v → allowsG g2 v = (allowsG b v && !allowsG a v))
    (s3 : ∀ v, VOK v → allowsG g3 v = (allowsG a v && allowsG b v))
    (s4 : ∀ v, VOK v → allowsG g4 v = (allowsG a v || allowsG b v))
    (bad : ¬(o = true ∧ o' = true ∧ p ≠ p')) (out : Out) (ok : out.ok) :
    (interR r p o p' o' g1 g2 g3 g4).allows out =
      ((TI.tm r a p o).allows out && (TI.tm r' b p' o').allows out) := by
  cases out with
  | absent => exact (inter_absent r a b g1 g2 g3 g4 p o p' o').2 bad
  | sel s v => exact inter_sel r r' e a b g1 g2 g3 g4 p o p' o' s1 s2 s3 s4 s v ok

theorem inter_sound (r r' : Term) (e : teq r r') (a b g1 g2 g3 g4 : GM) (p o p' o' : Bool)
    (s1 : ∀ v, VOK v → allowsG g1 v = (allowsG a v && !allowsG b v))
    (s2 : ∀ v, VOK v → allowsG g2 v = (allowsG b v && !allowsG a v))
    (s3 : ∀ v, VOK v → allowsG g3 v = (allowsG a v && allowsG b v))
    (s4 : ∀ v, VOK v → allowsG g4 v = (allowsG a v || allowsG b v)) (out : Out) (ok : out.ok)
    (h : ((TI.tm r a p o).allows out && (TI.tm r' b p' o').allows out) = true) :
    (interR r p o p' o' g1 g2 g3 g4).allows out = true := by
  cases out with
  | absent => exact (inter_absent r a b g1 g2 g3 g4 p o p' o').1 (by simpa [TI.allows] using h)
  | sel s v => rw [inter_sel r r' e a b g1 g2 g3 g4 p o p' o' s1 s2 s3 s4 s v ok]; exact h

/-- The four constraints `intersect/2` may compute, at every depth from some bound on. -/
theorem constraint_ops (a b : GM) (va : ValidG a) (vb : ValidG b) :
    ∃ K, ∀ depth, K ≤ depth → ∃ g1 g2 g3 g4 : GM,
      Elixir.HexSolver.Constraint.«difference/2» (DT depth) a.term b.term = .ok g1.term ∧
      Elixir.HexSolver.Constraint.«difference/2» (DT depth) b.term a.term = .ok g2.term ∧
      Elixir.HexSolver.Constraint.«intersect/2» (DT depth) a.term b.term = .ok g3.term ∧
      Elixir.HexSolver.Constraint.«union/2» (DT depth) a.term b.term = .ok g4.term ∧
      (∀ v, VOK v → allowsG g1 v = (allowsG a v && !allowsG b v)) ∧
      (∀ v, VOK v → allowsG g2 v = (allowsG b v && !allowsG a v)) ∧
      (∀ v, VOK v → allowsG g3 v = (allowsG a v && allowsG b v)) ∧
      (∀ v, VOK v → allowsG g4 v = (allowsG a v || allowsG b v)) := by
  obtain ⟨K1, d1⟩ := diff_full a b va vb
  obtain ⟨K2, d2⟩ := diff_full b a vb va
  obtain ⟨K3, d3⟩ := inter_full a b va vb
  obtain ⟨K4, d4⟩ := union_full a b va vb
  refine ⟨K1 + K2 + K3 + K4, fun depth hd => ?_⟩
  obtain ⟨g1, c1, -, s1⟩ := d1 (depth - K1)
  obtain ⟨g2, c2, -, s2⟩ := d2 (depth - K2)
  obtain ⟨g3, c3, -, s3⟩ := d3 (depth - K3)
  obtain ⟨g4, c4, -, s4⟩ := d4 (depth - K4)
  rw [show depth - K1 + K1 = depth by omega] at c1
  rw [show depth - K2 + K2 = depth by omega] at c2
  rw [show depth - K3 + K3 = depth by omega] at c3
  rw [show depth - K4 + K4 = depth by omega] at c4
  exact ⟨g1, g2, g3, g4, c1, c2, c3, c4, s1, s2, s3, s4⟩

theorem intersect_allows (left right outcome : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows:requires/3» Erlang.program.fun_table depth left right outcome = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows:ensures/3» Erlang.program.fun_table depth left right outcome = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «intersect_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨hl, hr⟩, ho⟩, hrepo⟩, hopt⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  obtain ⟨out, rfl, ook, -⟩ := out_spec ho
  have e : teq r r' := by
    simp only [«repo/1», bind, Except.bind, pure, Except.pure, eq_bool] at hrepo
    simpa [teqB] using hrepo
  have bad : ¬(o = true ∧ o' = true ∧ p ≠ p') := by
    simp only [«optional?/1», «positive?/1», bind, Except.bind, pure, Except.pure, ne_bool, boolT_teqB,
      andAlso_ok_boolT] at hopt
    cases p <;> cases p' <;> cases o <;> cases o' <;> simp_all [boolT, Erlang.erlang.«not/1»]
  obtain ⟨K, ops⟩ := constraint_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g1, g2, g3, g4, c1, c2, c3, c4, s1, s2, s3, s4⟩ := ops depth (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have hi := tintersect_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) e _ g1 g2 g3 g4 c1 c2 c3 c4
  have ta := tallows_code m (.tm r a p o) out
  have tb := tallows_code m (.tm r' b p' o') out
  have ti := tallowsR_code m (interR r p o p' o' g1 g2 g3 g4) out
  simp only [TI.term] at ta tb
  simp only [Lynx.apply_eq, «intersect_allows:ensures/3», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, hi, ta, tb, ti, andAlso_ok_boolT, eq_bool, boolT_teqB,
    inter_sem r r' e a b g1 g2 g3 g4 p o p' o' s1 s2 s3 s4 bad out ook]
  simp

/-! ### `difference/2` -/

/-- `difference/2` gives the package being absent the repo of the left term. -/
def fixR (r : Term) : TR → TR
  | .gone _ => .gone r
  | t => t

theorem repo_ne_any {r : Term} (h : RepoOK r) : r ≠ .atom "any" := by
  rcases h with rfl | ⟨b, l, v, rfl⟩ <;> simp

theorem inverse_tm (r c : Term) (p o : Bool) :
    Elixir.HexSolver.Term.«inverse/1» (tmT r c p o) = .ok (tmT r c (!p) o) := by
  cases p <;> simp [Elixir.HexSolver.Term.«inverse/1», Term.getMapKeys, Erlang.erlang.«not/1»,
    Erlang.maps.«update/3», Term.mapPut, tmT]

theorem interR_cases (r : Term) (p o p' o' : Bool) (g1 g2 g3 g4 : GM) :
    interR r p o p' o' g1 g2 g3 g4 = .none ∨ (∃ g q z, interR r p o p' o' g1 g2 g3 g4 = .tm r g q z) ∨
      interR r p o p' o' g1 g2 g3 g4 = .gone (.atom "any") := by
  cases p <;> cases p' <;> cases h1 : isE g1 <;> cases h2 : isE g2 <;> cases h3 : isE g3 <;> cases o <;> cases o' <;>
    simp [interR, h1, h2, h3]

@[simp] theorem gone_keys (r : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "package_range"] (goneT r) =
      [.atom "Elixir.HexSolver.Term", prT r CM.any.term] := by
  simp [Term.getMapKeys, goneT]

@[simp] theorem tm_keys (r c : Term) (p o : Bool) :
    Term.getMapKeys [.atom "__struct__", .atom "package_range"] (tmT r c p o) =
      [.atom "Elixir.HexSolver.Term", prT r c] := by
  simp [Term.getMapKeys, tmT]

@[simp] theorem pr_keys (r c : Term) :
    Term.getMapKeys [.atom "__struct__", .atom "repo"] (prT r c) = [.atom "Elixir.HexSolver.PackageRange", r] := by
  simp [Term.getMapKeys, prT]

@[simp] theorem pr_repo (r c : Term) : Term.getMapKeys [.atom "repo"] (prT r c) = [r] := by
  simp [Term.getMapKeys, prT]

@[simp] theorem gone_update (r r' : Term) :
    Erlang.maps.«update/3» (.atom "package_range") (prT r' CM.any.term) (goneT r) = .ok (goneT r') := by
  simp [Erlang.maps.«update/3», Term.mapPut, goneT]

@[simp] theorem gone_is_map (r : Term) : Erlang.erlang.«is_map/1» (goneT r) = .ok Term.true := rfl

theorem difference_code (r r' : Term) (a b : GM) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r') (e : teq r r')
    (D : Dispatcher) (g1 g2 g3 g4 : GM)
    (h1 : Elixir.HexSolver.Constraint.«difference/2» D a.term b.term = .ok g1.term)
    (h2 : Elixir.HexSolver.Constraint.«difference/2» D b.term a.term = .ok g2.term)
    (h3 : Elixir.HexSolver.Constraint.«intersect/2» D a.term b.term = .ok g3.term)
    (h4 : Elixir.HexSolver.Constraint.«union/2» D a.term b.term = .ok g4.term) :
    Elixir.HexSolver.Term.«difference/2» D (tmT r a.term p o) (tmT r' b.term p' o') =
      .ok (fixR r (interR r p o (!p') o' g1 g2 g3 g4)).term := by
  have hi := tintersect_code r r' a b p o (!p') o' hr hr' e D g1 g2 g3 g4 h1 h2 h3 h4
  simp only [Elixir.HexSolver.Term.«difference/2», tm_struct, inverse_tm, hi, bind, Except.bind]
  rcases interR_cases r p o (!p') o' g1 g2 g3 g4 with h | ⟨g, q, z, h⟩ | h <;> rw [h]
  · simp [Term.getMapKeys, fixR]
  · simp only [TR.term, tm_keys, pr_keys, fixR]
    split
    · rename_i heq; simp at heq; exact absurd heq (repo_ne_any hr)
    · rfl
  · simp [fixR, TR.term, tm_range, pr_repo, pr_update_repo]
    exact gone_update _ _

/-- `intersect/2` returns the package being absent from every repo. -/
def AnyGone (R : TR) : Prop := ∀ r', R = .gone r' → r' = .atom "any"

theorem interR_gone (r : Term) (p o p' o' : Bool) (g1 g2 g3 g4 : GM) : AnyGone (interR r p o p' o' g1 g2 g3 g4) := by
  intro r' h
  rcases interR_cases r p o p' o' g1 g2 g3 g4 with e | ⟨g, q, z, e⟩ | e <;> rw [e] at h <;> cases h
  rfl

theorem fix_same (r : Term) (R : TR) (hR : AnyGone R) (out : Out) (h : ∀ s v, out = .sel s v → teqB r s = true) :
    (fixR r R).allows out = R.allows out := by
  cases R with
  | gone r' =>
    rw [hR r' rfl]
    cases out with
    | absent => rfl
    | sel s v => simp [fixR, TR.allows, h s v rfl]
  | _ => rfl

theorem fix_sound (r : Term) (R : TR) (hR : AnyGone R) (out : Out) (h : R.allows out = true) :
    (fixR r R).allows out = true := by
  cases R with
  | gone r' =>
    rw [hR r' rfl] at h
    cases out with
    | absent => rfl
    | sel s v => simp [fixR, TR.allows] at h
  | _ => exact h

theorem difference_allows (left right outcome : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows:requires/3» Erlang.program.fun_table depth left right outcome = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows:ensures/3» Erlang.program.fun_table depth left right outcome = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨hl, hr⟩, ho⟩, hrepo⟩, hfrom⟩, hopt⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  obtain ⟨out, rfl, ook, -⟩ := out_spec ho
  have e : teq r r' := by
    simp only [«repo/1», bind, Except.bind, pure, Except.pure, eq_bool] at hrepo
    simpa [teqB] using hrepo
  have from_r : ∀ s v, out = .sel s v → teqB r s = true := by
    intro s v h
    subst h
    simp only [«repo/1», «from_repo?/2», bind, Except.bind, pure, Except.pure, eq_bool] at hfrom
    have : teq s r := by simpa [teqB] using hfrom
    simpa [teqB] using teq_symm this
  have bad : ¬(o = true ∧ o' = true ∧ p ≠ !p') := by
    simp only [«optional?/1», «positive?/1», bind, Except.bind, pure, Except.pure, eq_bool, boolT_teqB,
      andAlso_ok_boolT] at hopt
    cases p <;> cases p' <;> cases o <;> cases o' <;> simp_all [boolT, Erlang.erlang.«not/1»]
  obtain ⟨K, ops⟩ := constraint_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g1, g2, g3, g4, c1, c2, c3, c4, s1, s2, s3, s4⟩ := ops depth (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have hd := difference_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) e _ g1 g2 g3 g4 c1 c2 c3 c4
  have ta := tallows_code m (.tm r a p o) out
  have tb := tallows_code m (.tm r' b p' o') out
  have ti := tallowsR_code m (fixR r (interR r p o (!p') o' g1 g2 g3 g4)) out
  simp only [TI.term] at ta tb
  have sem := inter_sem r r' e a b g1 g2 g3 g4 p o (!p') o' s1 s2 s3 s4 bad out ook
  have inv := inv_allows (.tm r' b p' o') out
  simp only [TI.inv] at inv
  simp only [Lynx.apply_eq, «difference_allows:ensures/3», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, hd, ta, tb, ti, andAlso_ok_boolT, eq_bool, boolT_teqB, not_boolT,
    fix_same r _ (interR_gone _ _ _ _ _ _ _ _ _) out from_r, sem, inv]
  simp

theorem difference_sound (left right outcome : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_sound:requires/3» Erlang.program.fun_table depth left right outcome = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_sound:ensures/3» Erlang.program.fun_table depth left right outcome = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_sound:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, ho⟩, hrepo⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  obtain ⟨out, rfl, ook, -⟩ := out_spec ho
  have e : teq r r' := by
    simp only [«repo/1», bind, Except.bind, pure, Except.pure, eq_bool] at hrepo
    simpa [teqB] using hrepo
  obtain ⟨K, ops⟩ := constraint_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g1, g2, g3, g4, c1, c2, c3, c4, s1, s2, s3, s4⟩ := ops depth (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have hd := difference_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) e _ g1 g2 g3 g4 c1 c2 c3 c4
  have ta := tallows_code m (.tm r a p o) out
  have tb := tallows_code m (.tm r' b p' o') out
  have ti := tallowsR_code m (fixR r (interR r p o (!p') o' g1 g2 g3 g4)) out
  simp only [TI.term] at ta tb
  have sound := inter_sound r r' e a b g1 g2 g3 g4 p o (!p') o' s1 s2 s3 s4 out ook
  have inv := inv_allows (.tm r' b p' o') out
  simp only [TI.inv] at inv
  rw [inv] at sound
  have fix := fix_sound r (interR r p o (!p') o' g1 g2 g3 g4) (interR_gone _ _ _ _ _ _ _ _ _) out
  simp only [Lynx.apply_eq, «difference_sound:ensures/3», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, hd, ta, tb, ti, andAlso_ok_boolT, not_boolT]
  revert sound fix
  cases (TI.tm r a p o).allows out <;> cases (TI.tm r' b p' o').allows out <;>
    cases (fixR r (interR r p o (!p') o' g1 g2 g3 g4)).allows out <;>
    cases (interR r p o (!p') o' g1 g2 g3 g4).allows out <;> simp [boolT]

/-! ### `relation/2,3` -/

inductive Rel where
  | subset
  | disjoint
  | overlapping
  deriving DecidableEq

@[reducible] def Rel.term : Rel → Term
  | .subset => .atom "subset"
  | .disjoint => .atom "disjoint"
  | .overlapping => .atom "overlapping"

/-- `do_relation/2`, given whether the packages are compatible, whether the right
constraint allows every version of the left one and the other way around, and
whether the constraints allow a common version, asked each way. -/
def doRel (c allBA allAB anyAB anyBA p p' : Bool) : Rel :=
  match p', p with
  | true, true => if !c then .disjoint else if allBA then .subset else if !anyAB then .disjoint else .overlapping
  | true, false => if !c then .overlapping else if allAB then .disjoint else .overlapping
  | false, true => if !c then .subset else if !anyBA then .subset else if allBA then .disjoint else .overlapping
  | false, false => if !c then .overlapping else if allAB then .subset else .overlapping

/-- `relation/3` given what `do_relation/2` returns. -/
def relR (opts absentL p o p' o' : Bool) : Rel → Rel
  | .subset =>
    if o' && !p then (if absentL then .disjoint else .overlapping)
    else if o && p' && !o' then .overlapping
    else if !opts && o && p && o' && !p' then .overlapping
    else if opts && o && o' then .disjoint else .subset
  | .disjoint => if o && !o' && !p' then .overlapping else if opts && o && o' then .disjoint else .disjoint
  | .overlapping => if opts && o && o' then .disjoint else .overlapping

theorem teqB_pair (r r' x : Term) : teqB (.tuple #[r, x]) (.tuple #[r', x]) = teqB r r' := by
  simp [teqB, teq, Term.compare_tuple, List.compareLex]
  cases Term.compare (r.fuel r') r r' <;> simp

theorem compat_gen (r r' c c' : Term) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r') :
    Elixir.HexSolver.Term.«compatible_package?/2» (tmT r c p o) (tmT r' c' p' o') = .ok (boolT (teqB r r')) := by
  rcases hr with rfl | ⟨b, l, h, rfl⟩ <;> rcases hr' with rfl | ⟨b', l', h', rfl⟩ <;>
    simp only [Elixir.HexSolver.Term.«compatible_package?/2», tmT, prT] <;> hs_maps <;> hs_skip <;>
    simp only [eq_bool, teqB_pair]

theorem do_rel_code (r r' : Term) (a b : GM) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r') (D : Dispatcher)
    (x1 x2 x3 x4 : Bool)
    (h1 : Elixir.HexSolver.Constraint.«allows_all?/2» D b.term a.term = .ok (boolT x1))
    (h2 : Elixir.HexSolver.Constraint.«allows_all?/2» D a.term b.term = .ok (boolT x2))
    (h3 : Elixir.HexSolver.Constraint.«allows_any?/2» D a.term b.term = .ok (boolT x3))
    (h4 : Elixir.HexSolver.Constraint.«allows_any?/2» D b.term a.term = .ok (boolT x4)) :
    Elixir.HexSolver.Term.«do_relation/2» D (tmT r a.term p o) (tmT r' b.term p' o') =
      .ok (doRel (teqB r r') x1 x2 x3 x4 p p').term := by
  simp only [Elixir.HexSolver.Term.«do_relation/2», compat_gen r r' a.term b.term p o p' o' hr hr', tm_struct,
    tm_positive, tm_constraint, bind, Except.bind, pure, Except.pure]
  cases p <;> cases p' <;> simp [h1, h2, h3, h4, doRel, Term.isMember, Except.tryWith, ne_bool, not_boolT] <;>
    cases teqB r r' <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> rfl

theorem kw_false :
    Elixir.Keyword.«get/3» (.list [.tuple #[.atom "optionals", .atom "false"]]) (.atom "optionals") (.atom "true") =
      .ok (boolT false) := by
  simp [Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Term.list, Except.tryWith]

theorem kw_nil : Elixir.Keyword.«get/3» .nil (.atom "optionals") (.atom "true") = .ok (boolT true) := by
  simp [Elixir.Keyword.«get/3», Erlang.lists.«keyfind/3», Except.tryWith]

@[simp] theorem tm_map_get_positive (r c : Term) (p o : Bool) :
    Erlang.erlang.«map_get/2» (.atom "positive") (tmT r c p o) = .ok (boolT p) := by
  simp [Erlang.erlang.«map_get/2», tmT]

theorem repo_any_false {r : Term} (h : RepoOK r) : teqB r (.atom "any") = false := by
  cases e : teqB r (.atom "any")
  · rfl
  · exact absurd ((teqB_atom _ _).mp e) (repo_ne_any h)

theorem absent_tm (r c : Term) (p o : Bool) (h : RepoOK r) :
    Elixir.HexSolver.Term.«absent?/1» (tmT r c p o) = .ok (boolT false) := by
  simp only [Elixir.HexSolver.Term.«absent?/1», tm_keys, pr_keys, eq_bool, repo_any_false h,
    Lynx.Except.withNext_eq]

theorem relation_code (r r' : Term) (a b : Term) (p o p' o' : Bool) (hr : RepoOK r) (D : Dispatcher)
    (opts : Bool) (optsT : Term)
    (hk : Elixir.Keyword.«get/3» optsT (.atom "optionals") (.atom "true") = .ok (boolT opts)) (d : Rel)
    (hd : Elixir.HexSolver.Term.«do_relation/2» D (tmT r a p o) (tmT r' b p' o') = .ok d.term) :
    Elixir.HexSolver.Term.«relation/3» D (tmT r a p o) (tmT r' b p' o') optsT = .ok (relR opts false p o p' o' d).term := by
  simp only [Elixir.HexSolver.Term.«relation/3», hk, hd, tm_map_get_optional, tm_map_get_positive, absent_tm r a p o hr,
    tm_optional, bind, Except.bind, pure, Except.pure]
  cases d <;> cases p <;> cases o <;> cases p' <;> cases o' <;> cases opts <;>
    simp [relR, Erlang.erlang.«not/1», Term.isMember, Except.tryWith, boolT]

theorem subset_cond : ∀ p o p' o' c x1 x2 x3 x4 : Bool,
    relR false false p o p' o' (doRel c x1 x2 x3 x4 p p') = .subset →
      (p = true ∧ p' = true ∧ c = true ∧ x1 = true ∧ ¬(o = true ∧ o' = false)) ∨
      (p = true ∧ p' = false ∧ (c = false ∨ x4 = false) ∧ ¬(o = true ∧ o' = true)) ∨
      (p = false ∧ p' = false ∧ c = true ∧ x2 = true ∧ o' = false) := by
  intro p o p' o' c x1 x2 x3 x4
  cases p <;> cases o <;> cases p' <;> cases o' <;> cases c <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;>
    decide

theorem disjoint_cond : ∀ p o p' o' c x1 x2 x3 x4 : Bool,
    relR false false p o p' o' (doRel c x1 x2 x3 x4 p p') = .disjoint →
      (p = true ∧ p' = true ∧ (c = false ∨ (x1 = false ∧ x3 = false))) ∨
      (p = false ∧ p' = true ∧ c = true ∧ x2 = true) ∨
      (p = true ∧ p' = false ∧ c = true ∧ x1 = true ∧ ¬(o = true ∧ o' = false)) := by
  intro p o p' o' c x1 x2 x3 x4
  cases p <;> cases o <;> cases p' <;> cases o' <;> cases c <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;>
    decide

theorem optionals_cond : ∀ p o p' o' : Bool, ∀ d : Rel, ¬(o = true ∧ o' = true) →
    relR true false p o p' o' d = relR false false p o p' o' d := by
  intro p o p' o' d
  cases p <;> cases o <;> cases p' <;> cases o' <;> cases d <;> decide

theorem teqB_apart {r r' s : Term} (c : teqB r r' = false) (h1 : teqB r s = true) (h2 : teqB r' s = true) : False := by
  have t1 : teq r s := by simpa [teqB] using h1
  have t2 : teq r' s := by simpa [teqB] using h2
  have : teq r r' := Term.compare_eq_trans t1 (teq_symm t2)
  simp [teqB, this] at c

/-- The semantic facts about two constraints that `do_relation/2` asks about. -/
structure RelFacts (a b : GM) (x1 x2 x3 x4 : Bool) : Prop where
  f1 : x1 = true → ∀ v, VOK v → allowsG a v = true → allowsG b v = true
  f2 : x2 = true → ∀ v, VOK v → allowsG b v = true → allowsG a v = true
  f3 : x3 = false → ∀ v, VOK v → allowsG a v = true → allowsG b v = false
  f4 : x4 = false → ∀ v, VOK v → allowsG b v = true → allowsG a v = false

theorem rel_subset_sound (r r' : Term) (a b : GM) (p o p' o' x1 x2 x3 x4 : Bool) (hr : RepoOK r) (hr' : RepoOK r')
    (F : RelFacts a b x1 x2 x3 x4)
    (h : relR false false p o p' o' (doRel (teqB r r') x1 x2 x3 x4 p p') = .subset) (out : Out) (ok : out.ok)
    (hl : (TI.tm r a p o).allows out = true) : (TI.tm r' b p' o').allows out = true := by
  have cond := subset_cond _ _ _ _ _ _ _ _ _ h
  cases out with
  | absent =>
    simp only [TI.allows] at hl ⊢
    revert hl cond
    cases p <;> cases o <;> cases p' <;> cases o' <;> simp
  | sel s v =>
    have hv : VOK v := ok
    simp only [TI.allows, repo_any_false hr, repo_any_false hr', Bool.false_or] at hl ⊢
    rcases cond with ⟨rfl, rfl, hc, hx, -⟩ | ⟨rfl, rfl, hc, -⟩ | ⟨rfl, rfl, hc, hx, -⟩
    · have ec := teqB_congr (r := r) (r' := r') (by simpa [teqB] using hc) s
      have f := F.f1 hx v hv
      revert hl f
      rw [← ec]
      cases teqB r s <;> cases allowsG a v <;> cases allowsG b v <;> simp
    · have f := fun h => F.f4 h v hv
      have ap := @teqB_apart r r' s
      revert hl hc f ap
      cases teqB r r' <;> cases x4 <;> cases teqB r s <;> cases teqB r' s <;> cases allowsG a v <;>
        cases allowsG b v <;> simp
    · have ec := teqB_congr (r := r) (r' := r') (by simpa [teqB] using hc) s
      have f := F.f2 hx v hv
      revert hl f
      rw [← ec]
      cases teqB r s <;> cases allowsG a v <;> cases allowsG b v <;> simp

theorem rel_disjoint_sound (r r' : Term) (a b : GM) (p o p' o' x1 x2 x3 x4 : Bool) (hr : RepoOK r) (hr' : RepoOK r')
    (F : RelFacts a b x1 x2 x3 x4) (noPO : ¬(p' = true ∧ o' = true))
    (h : relR false false p o p' o' (doRel (teqB r r') x1 x2 x3 x4 p p') = .disjoint) (out : Out) (ok : out.ok)
    (hl : (TI.tm r a p o).allows out = true) (hm : (TI.tm r' b p' o').allows out = true) : False := by
  have cond := disjoint_cond _ _ _ _ _ _ _ _ _ h
  cases out with
  | absent =>
    simp only [TI.allows] at hl hm
    revert hl hm cond noPO
    cases p <;> cases o <;> cases p' <;> cases o' <;> simp
  | sel s v =>
    have hv : VOK v := ok
    simp only [TI.allows, repo_any_false hr, repo_any_false hr', Bool.false_or] at hl hm
    rcases cond with ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc, hx⟩ | ⟨rfl, rfl, hc, hx, -⟩
    · have f := fun h => F.f3 h v hv
      have ap := @teqB_apart r r' s
      revert hl hm hc f ap
      cases teqB r r' <;> cases x1 <;> cases x3 <;> cases teqB r s <;> cases teqB r' s <;> cases allowsG a v <;>
        cases allowsG b v <;> simp
    · have ec := teqB_congr (r := r) (r' := r') (by simpa [teqB] using hc) s
      have f := F.f2 hx v hv
      revert hl hm f
      rw [← ec]
      cases teqB r s <;> cases allowsG a v <;> cases allowsG b v <;> simp
    · have ec := teqB_congr (r := r) (r' := r') (by simpa [teqB] using hc) s
      have f := F.f1 hx v hv
      revert hl hm f
      rw [← ec]
      cases teqB r s <;> cases allowsG a v <;> cases allowsG b v <;> simp

/-- `allows_any?/2` on two constraints, which allows a common version or are both empty. -/
noncomputable def anyM (a b : GM) : Bool := (isE a && isE b) || semAny a b

theorem anyM_code (a b : GM) (ha : ValidG a) (hb : ValidG b) (n : Nat) :
    Elixir.HexSolver.Constraint.«allows_any?/2» (DT (n + 1)) a.term b.term = .ok (boolT (anyM a b)) := by
  cases ea : isE a <;> cases eb : isE b
  · rw [any_gm a b ha hb (by simp [ea]) n]; simp [anyM, ea]
  · rw [any_gm a b ha hb (by simp [ea]) n]; simp [anyM, ea]
  · rw [any_gm a b ha hb (by simp [eb]) n]; simp [anyM, eb]
  · rw [isE_one ea, isE_one eb, GM.term, any_empty_code, show CM.empty.term = (GM.one .empty).term from rfl, empty_code]
    simp [anyM, isE]

/-- The constraint functions `do_relation/2` calls, at every depth from some bound on. -/
theorem rel_ops (a b : GM) (va : ValidG a) (vb : ValidG b) :
    ∃ K, ∀ depth, K ≤ depth →
      Elixir.HexSolver.Constraint.«allows_all?/2» (DT depth) b.term a.term = .ok (boolT (semAll b a)) ∧
      Elixir.HexSolver.Constraint.«allows_all?/2» (DT depth) a.term b.term = .ok (boolT (semAll a b)) ∧
      Elixir.HexSolver.Constraint.«allows_any?/2» (DT depth) a.term b.term = .ok (boolT (anyM a b)) ∧
      Elixir.HexSolver.Constraint.«allows_any?/2» (DT depth) b.term a.term = .ok (boolT (anyM b a)) := by
  obtain ⟨K1, h1⟩ := all_gm b a vb va
  obtain ⟨K2, h2⟩ := all_gm a b va vb
  refine ⟨K1 + K2 + 1, fun depth hd => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := h1 (depth - K1); rwa [show depth - K1 + K1 = depth by omega] at this
  · have := h2 (depth - K2); rwa [show depth - K2 + K2 = depth by omega] at this
  · have := anyM_code a b va vb (depth - 1); rwa [show depth - 1 + 1 = depth by omega] at this
  · have := anyM_code b a vb va (depth - 1); rwa [show depth - 1 + 1 = depth by omega] at this

theorem rel_facts (a b : GM) : RelFacts a b (semAll b a) (semAll a b) (anyM a b) (anyM b a) where
  f1 h v hv av := (semAll_iff b a).mp h v hv av
  f2 h v hv bv := (semAll_iff a b).mp h v hv bv
  f3 h v hv av := by
    cases bv : allowsG b v
    · rfl
    · have : semAny a b = true := (semAny_iff a b).mpr ⟨v, hv, av, bv⟩
      simp [anyM, this] at h
  f4 h v hv bv := by
    cases av : allowsG a v
    · rfl
    · have : semAny b a = true := (semAny_iff b a).mpr ⟨v, hv, bv, av⟩
      simp [anyM, this] at h

def Rel.isSub : Rel → Bool
  | .subset => true
  | _ => false

def Rel.isDis : Rel → Bool
  | .disjoint => true
  | _ => false

@[simp] theorem rel_subsetB (x : Rel) : teqB x.term (.atom "subset") = x.isSub := by
  cases x <;> simp [Rel.term, Rel.isSub]

@[simp] theorem rel_disjointB (x : Rel) : teqB x.term (.atom "disjoint") = x.isDis := by
  cases x <;> simp [Rel.term, Rel.isDis]

/-- `compatible_package?/2` returns a boolean on the terms `term/1` builds, whatever their repos. -/
theorem compat_bool (r r' c c' : Term) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r') :
    ∃ b, Elixir.HexSolver.Term.«compatible_package?/2» (tmT r c p o) (tmT r' c' p' o') = .ok (boolT b) := by
  rcases hr with rfl | ⟨b, l, h, rfl⟩ <;> rcases hr' with rfl | ⟨b', l', h', rfl⟩ <;>
    simp only [Elixir.HexSolver.Term.«compatible_package?/2», tmT, prT] <;> hs_maps <;> hs_skip <;>
    simp [eq_bool]

@[simp] theorem pr_name (r c : Term) : Term.getMapKeys [.atom "name"] (prT r c) = [fooT] := by
  simp [Term.getMapKeys, prT]

/-- The terms of the laws are on the same package, so `satisfies?/2` is whether `relation/3` returns
`:subset`, whatever their repos. -/
theorem satisfies_code (r r' : Term) (a b : Term) (p o p' o' : Bool) (hr : RepoOK r) (hr' : RepoOK r')
    (D : Dispatcher) (x : Rel)
    (hx : Elixir.HexSolver.Term.«relation/3» D (tmT r a p o) (tmT r' b p' o') .nil = .ok x.term) :
    Elixir.HexSolver.Term.«satisfies?/2» D (tmT r a p o) (tmT r' b p' o') = .ok (boolT x.isSub) := by
  obtain ⟨c, hc⟩ := compat_bool r r' a b p o p' o' hr hr'
  cases c <;>
    simp only [Elixir.HexSolver.Term.«satisfies?/2», Elixir.HexSolver.Term.«satisfies?/3», tm_struct, hc, hx,
      bind, Except.bind, pure, Except.pure, tm_range, pr_name, eq_bool, teqB_self, Except.orElse_true,
      Except.orElse_false, boolT, Except.andAlso_true, rel_subsetB, Lynx.Except.withNext_eq]

theorem relation_subset (left right outcome : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «relation_subset:requires/3» Erlang.program.fun_table depth left right outcome = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «relation_subset:ensures/3» Erlang.program.fun_table depth left right outcome = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «relation_subset:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, ho⟩, hpo⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  obtain ⟨out, rfl, ook, -⟩ := out_spec ho
  have noPO : ¬(p' = true ∧ o' = true) := by
    simp only [«optional?/1», «positive?/1», bind, Except.bind, pure, Except.pure] at hpo
    cases p' <;> cases o' <;> simp_all [boolT, Erlang.erlang.«not/1»]
  obtain ⟨K, ops⟩ := rel_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ops depth (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have hdo := do_rel_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) _ _ _ _ _ h1 h2 h3 h4
  have hrel := relation_code r r' a.term b.term p o p' o' (repo_spec hrl) _ false _ kw_false _ hdo
  have sound := rel_subset_sound r r' a b p o p' o' _ _ _ _ (repo_spec hrl) (repo_spec hrr) (rel_facts a b) (out := out)
  have ta := tallows_code m (.tm r a p o) out
  have tb := tallows_code m (.tm r' b p' o') out
  simp only [TI.term] at ta tb
  simp only [Lynx.apply_eq, «relation_subset:ensures/3», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, hrel, ta, tb, eq_bool, rel_subsetB, rel_disjointB]
  revert sound
  generalize relR false false p o p' o' _ = x
  cases x <;> cases (TI.tm r a p o).allows out <;> cases (TI.tm r' b p' o').allows out <;>
    simp [ook, boolT, Rel.isSub, Rel.isDis]

theorem relation_disjoint (left right outcome : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «relation_disjoint:requires/3» Erlang.program.fun_table depth left right outcome = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «relation_disjoint:ensures/3» Erlang.program.fun_table depth left right outcome = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «relation_disjoint:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, ho⟩, hpo⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  obtain ⟨out, rfl, ook, -⟩ := out_spec ho
  have noPO : ¬(p' = true ∧ o' = true) := by
    simp only [«optional?/1», «positive?/1», bind, Except.bind, pure, Except.pure] at hpo
    cases p' <;> cases o' <;> simp_all [boolT, Erlang.erlang.«not/1»]
  obtain ⟨K, ops⟩ := rel_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ops depth (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have hdo := do_rel_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) _ _ _ _ _ h1 h2 h3 h4
  have hrel := relation_code r r' a.term b.term p o p' o' (repo_spec hrl) _ false _ kw_false _ hdo
  have sound := rel_disjoint_sound r r' a b p o p' o' _ _ _ _ (repo_spec hrl) (repo_spec hrr) (rel_facts a b) noPO
    (out := out)
  have ta := tallows_code m (.tm r a p o) out
  have tb := tallows_code m (.tm r' b p' o') out
  simp only [TI.term] at ta tb
  simp only [Lynx.apply_eq, «relation_disjoint:ensures/3», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, hrel, ta, tb, eq_bool, rel_subsetB, rel_disjointB]
  revert sound
  generalize relR false false p o p' o' _ = x
  cases x <;> cases (TI.tm r a p o).allows out <;> cases (TI.tm r' b p' o').allows out <;>
    simp [ook, boolT, Rel.isSub, Rel.isDis, Erlang.erlang.«not/1»]

theorem relation_optionals (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «relation_optionals:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «relation_optionals:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «relation_optionals:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hoo⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  have noOO : ¬(o = true ∧ o' = true) := by
    simp only [«optional?/1», bind, Except.bind, pure, Except.pure] at hoo
    cases o <;> cases o' <;> simp_all [boolT, Erlang.erlang.«not/1»]
  obtain ⟨K, ops⟩ := rel_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ops depth (by omega)
  have hdo := do_rel_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) _ _ _ _ _ h1 h2 h3 h4
  have hf := relation_code r r' a.term b.term p o p' o' (repo_spec hrl) _ false _ kw_false _ hdo
  have ht := relation_code r r' a.term b.term p o p' o' (repo_spec hrl) _ true _ kw_nil _ hdo
  simp only [Lynx.apply_eq, «relation_optionals:ensures/2», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, Elixir.HexSolver.Term.«relation/2», hf, ht, eq_bool,
    optionals_cond p o p' o' _ noOO, teqB_self]
  rfl

theorem satisfies_relation (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «satisfies_relation:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «satisfies_relation:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «satisfies_relation:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨r, c, a, p, o, rfl, hc, va, hrl⟩ := term_spec hl
  obtain ⟨r', c', b, p', o', rfl, hc', vb, hrr⟩ := term_spec hr
  obtain ⟨K, ops⟩ := rel_ops a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ops depth (by omega)
  have hdo := do_rel_code r r' a b p o p' o' (repo_spec hrl) (repo_spec hrr) _ _ _ _ _ h1 h2 h3 h4
  have ht := relation_code r r' a.term b.term p o p' o' (repo_spec hrl) _ true _ kw_nil _ hdo
  simp only [Lynx.apply_eq, «satisfies_relation:ensures/2», term_code _ _ _ _ _ hc, term_code _ _ _ _ _ hc', TI.term,
    bind, Except.bind, Elixir.HexSolver.Term.«relation/2»,
    satisfies_code r r' a.term b.term p o p' o' (repo_spec hrl) (repo_spec hrr) _ _ ht, ht, eq_bool, rel_subsetB, rel_disjointB,
    teqB_self]
  rfl

end HexSolverLaws
