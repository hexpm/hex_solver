module

public import Lynx
public import HexSolverLaws.Difference
public import HexSolverLaws.Compare

@[expose] public section

open Lynx

/-!
A model of the constraints `constraint?/1` accepts, built by `constraint/1`:
one `Empty`, `Version` or `Range` struct, or a union of pieces as `GM.union`.
`Constraint.allows?/2` on a union of any number of pieces calls itself on each
piece through `Enum.any?/2`, which takes one level of call depth.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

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


/-! ### The constraints `constraint?/1` accepts -/

/-- The range a piece stands for, as `to_range/1` builds it. -/
def toR : CM → RM
  | .ver v => pointR v
  | .range r => r
  | .empty => RM.unbounded
  | .any => RM.unbounded

/-- A valid canonical range whose bounds have valid pre-release identifiers. -/
def goodR (r : RM) : Prop := validR r = true ∧ canonR r = true ∧ bok r.lo ∧ bok r.hi

/-- A piece of a union as `piece?/1` accepts it. -/
def PieceOK : CM → Prop
  | .ver v => PreOK v.2.2.2
  | .range r => goodR r ∧ (r.lo.isSome || r.hi.isSome) = true
  | _ => False

/-- `adjacent?/2` on two ranges. -/
def adjR (l r : RM) : Bool := oeqB l.hi r.lo && ((l.ih && !r.il) || (!l.ih && r.il))

/-- Consecutive pieces of a union. -/
def Apart (p q : CM) : Prop := slowerC p q = true ∧ adjR (toR p) (toR q) = false

def ChainA : List CM → Prop
  | p :: q :: rest => Apart p q ∧ ChainA (q :: rest)
  | _ => True

def UnionOK (ps : List CM) : Prop := 2 ≤ ps.length ∧ (∀ p ∈ ps, PieceOK p) ∧ ChainA ps

/-- A constraint: one struct, or a union of pieces. -/
inductive GM where
  | one (c : CM)
  | union (ps : List CM)

@[reducible] def GM.term : GM → Term
  | .one c => c.term
  | .union ps => unionL ps

def ValidG : GM → Prop
  | .one .empty => True
  | .one (.ver v) => PreOK v.2.2.2
  | .one (.range r) => goodR r
  | .one .any => False
  | .union ps => UnionOK ps

theorem bterm_eq_code (a b : Option VS) :
    Erlang.erlang.«==/2» (bterm a) (bterm b) = .ok (boolT (oeqB a b)) := by
  cases a <;> cases b
  · exact nil_eq_nil
  · rename_i b; obtain ⟨b1, b2, b3, b4⟩ := b; exact nil_eq_ver b1 b2 b3 b4
  · rename_i a; obtain ⟨a1, a2, a3, a4⟩ := a; exact ver_eq_nil a1 a2 a3 a4
  · rename_i a b
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    rw [bterm, bterm, VS.term, VS.term, version_eq]
    simp only [oeqB, vc, VS.key]
    by_cases e : tcmp (key a1 a2 a3 a4) (key b1 b2 b3 b4) = .eq
    · simp [e]
    · have f : (tcmp (key a1 a2 a3 a4) (key b1 b2 b3 b4) == .eq) = false := by simpa using e
      simp [e, f]

open Elixir.HexSolver in
theorem to_range_code (c : CM) (h : PieceOK c) : Constraint.«to_range/1» c.term = .ok (toR c).term := by
  cases c with
  | ver v => simp [Constraint.«to_range/1», toR, pointR, Term.getMapKeys]
  | range r => simp [Constraint.«to_range/1», toR, Term.getMapKeys]
  | empty => exact h.elim
  | any => exact h.elim

open Elixir.HexSolver in
theorem to_range_rm (r : RM) : Constraint.«to_range/1» r.term = .ok r.term := by
  simp [Constraint.«to_range/1», Term.getMapKeys]

open Elixir.HexSolver in
theorem adjacent_code (l r : RM) : Constraint.«adjacent?/2» l.term r.term = .ok (boolT (adjR l r)) := by
  simp only [Constraint.«adjacent?/2», to_range_rm]
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_maps
  simp only [bterm_eq_code, adjR]
  cases oeqB hi lo' <;> cases il <;> cases ih <;> cases il' <;> cases ih' <;> rfl

theorem bterm_inj {a b : Option VS} (h : bterm a = bterm b) : a = b := by
  cases a <;> cases b <;> simp [bterm, VS.term] at h ⊢
  rename_i a b
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp_all

theorem boolT_inj {a b : Bool} (h : boolT a = boolT b) : a = b := by
  cases a <;> cases b <;> simp_all

theorem rm_term_inj {r s : RM} (h : r.term = s.term) : r = s := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨lo', hi', il', ih'⟩ := s
  simp only [RM.term, Term.map.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [bterm_inj h1, bterm_inj h2, boolT_inj h3, boolT_inj h4]

theorem range_good {r : Term} (h : «range?/1» r = .ok Term.true) (hc : «canonical?/1» r = .ok Term.true) :
    ∃ mn mx im iM l, r = .tuple #[mn, mx, im, iM] ∧ «range/1» r = .ok (RM.term l) ∧ goodR l ∧
      (l.lo = none → mn = .atom "nil") ∧ (l.hi = none → mx = .atom "nil") := by
  obtain ⟨mn, mx, im, iM, rfl, hn, hx, hi, hI, hv⟩ := range_spec h
  obtain ⟨lo, hlo, plo, nlo⟩ := bound_pre hn
  obtain ⟨hi', hhi, phi, nhi⟩ := bound_pre hx
  obtain ⟨il, rfl⟩ := bool_opt hi
  obtain ⟨ih, rfl⟩ := bool_opt hI
  have built : «range/1» (.tuple #[mn, mx, boolT il, boolT ih]) = .ok (RM.term ⟨lo, hi', il, ih⟩) := by
    simp only [«range/1», hlo, hhi]
    rfl
  obtain ⟨l, hl, lv, lc, -, -⟩ := range_canon h hc
  rw [built] at hl
  have e : RM.term ⟨lo, hi', il, ih⟩ = l.term := by simpa using hl
  cases rm_term_inj e
  exact ⟨mn, mx, boolT il, boolT ih, _, rfl, built, ⟨lv, lc, plo, phi⟩, nlo, nhi⟩

theorem piece_spec {t : Term} (h : «piece?/1» t = .ok Term.true) :
    ∃ c, «constraint/1» t = .ok c.term ∧ PieceOK c := by
  rw [«piece?/1».eq_def] at h
  split at h
  · rename_i v
    obtain ⟨a, b, c, p, rfl, hp⟩ := version_pre h
    exact ⟨.ver (a, b, c, p), rfl, hp⟩
  · rename_i r mn mx _ _
    simp only [Term.«true», Except.andAlso_eq_true, Except.orElse_eq_true] at h
    obtain ⟨⟨hr, hc⟩, hn⟩ := h
    obtain ⟨mn', mx', im, iM, l, e, built, good, nlo, nhi⟩ := range_good hr hc
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at e
    obtain ⟨rfl, rfl, -, -⟩ := e
    refine ⟨.range l, by simpa [«constraint/1»] using built, good, ?_⟩
    simp only [Bool.or_eq_true]
    rcases hn with hn | hn
    · left
      cases e : l.lo
      · rw [nlo e] at hn; simp [nil_ne_nil] at hn
      · rfl
    · right
      cases e : l.hi
      · rw [nhi e] at hn; simp [nil_ne_nil] at hn
      · rfl
  · simp at h

theorem piece_shape {c : CM} (h : PieceOK c) : (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  cases c with
  | ver x => exact .inl ⟨x, rfl⟩
  | range r => exact .inr ⟨r, rfl⟩
  | empty => exact h.elim
  | any => exact h.elim

open Elixir.HexSolver in
theorem adjacent_piece_code (c d : CM) (hc : PieceOK c) (hd : PieceOK d) :
    Constraint.«adjacent?/2» c.term d.term = .ok (boolT (adjR (toR c) (toR d))) := by
  rw [← adjacent_code]
  simp only [Constraint.«adjacent?/2», to_range_code c hc, to_range_code d hd, to_range_rm]

theorem apart_code (c d : CM) (hc : PieceOK c) (hd : PieceOK d) :
    «apart?/2» c.term d.term = .ok (boolT (slowerC c d && !adjR (toR c) (toR d))) := by
  simp only [«apart?/2», slowerC_code c d (piece_shape hc) (piece_shape hd), adjacent_piece_code c d hc hd,
    bind, Except.bind, not_boolT, andAlso_ok_boolT]

theorem constraints_cons (h t : Term) :
    «constraints/1» (.cons h t) = (do let a ← «constraint/1» h; let b ← «constraints/1» t; pure (.cons a b)) := by
  rw [«constraints/1».eq_def]

theorem pieces_spec : ∀ {t : Term}, «pieces?/1» t = .ok Term.true →
    ∃ p ps h rest, t = .cons h rest ∧ «constraint/1» h = .ok p.term ∧
      «constraints/1» t = .ok (Term.list ((p :: ps).map CM.term)) ∧ (∀ x ∈ p :: ps, PieceOK x) ∧ ChainA (p :: ps) := by
  intro t ht
  induction t using «pieces?/1».induct with
  | case1 piece =>
    rw [«pieces?/1».eq_def] at ht
    obtain ⟨c, hc, ok⟩ := piece_spec ht
    refine ⟨c, [], piece, .nil, rfl, hc, ?_, by simpa using ok, trivial⟩
    simp [hc, «constraints/1»]
  | case2 piece next rest' ih =>
    rw [«pieces?/1».eq_def] at ht
    simp only [Term.«true», Except.andAlso_eq_true] at ht
    obtain ⟨⟨hp, hr⟩, ha⟩ := ht
    obtain ⟨q, qs, h', r', e, hq, hqs, oks, chain⟩ := ih hr
    simp only [Term.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨c, hc, okc⟩ := piece_spec hp
    have okq : PieceOK q := oks q List.mem_cons_self
    simp only [hc, hq, bind, Except.bind, apart_code c q okc okq, Except.ok.injEq, boolT_true_iff,
      Bool.and_eq_true, Bool.not_eq_true'] at ha
    refine ⟨c, q :: qs, piece, _, rfl, hc, ?_, ?_, ⟨ha.1, ha.2⟩, chain⟩
    · rw [constraints_cons, hc]
      simp only [bind, Except.bind]
      rw [hqs]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact okc
      · exact oks x hx
  | case3 t n1 n2 =>
    rw [«pieces?/1».eq_def] at ht
    split at ht
    · exact absurd rfl (n1 _)
    · exact absurd rfl (n2 _ _ _)
    · simp at ht

def allowsG : GM → VS → Bool
  | .one c, v => allowsC c v
  | .union ps, v => anyC ps v

open Elixir.HexSolver in
theorem allowsG_code (n : Nat) (g : GM) (v : VS) :
    Constraint.«allows?/2» (DT (n + 1)) g.term v.term = .ok (boolT (allowsG g v)) := by
  cases g with
  | one c => exact constraint_allows_code _ c v
  | union ps => exact allows_unionL n ps v

theorem some_allows_code (D : Dispatcher) (v : VS) :
    ∀ (ps : List CM) (t : Term), «constraints/1» t = .ok (Term.list (ps.map CM.term)) →
      «some_allows?/2» D t v.term = .ok (boolT (anyC ps v))
  | [], t, h => by
    match t with
    | .nil => rfl
    | .cons a rest =>
      rw [constraints_cons] at h
      cases h1 : «constraint/1» a <;> cases h2 : «constraints/1» rest <;> simp [h1, h2, bind, Except.bind] at h
    | .integer _ | .float _ | .atom _ | .reference _ | .function _ _ _ _ _ | .pid _ | .tuple _ | .map _
    | .bitstring _ _ _ => simp [«constraints/1»] at h
  | p :: ps, t, h => by
    match t with
    | .nil => simp [«constraints/1»] at h
    | .cons a rest =>
      rw [constraints_cons] at h
      cases h1 : «constraint/1» a <;> cases h2 : «constraints/1» rest <;> simp [h1, h2, bind, Except.bind] at h
      obtain ⟨rfl, e⟩ := h
      rw [«some_allows?/2».eq_def]
      simp only [h1, bind, Except.bind, constraint_allows_code, some_allows_code D v ps rest (by rw [h2, e])]
      simp [anyC, orElse_ok_boolT]
    | .integer _ | .float _ | .atom _ | .reference _ | .function _ _ _ _ _ | .pid _ | .tuple _ | .map _
    | .bitstring _ _ _ => simp [«constraints/1»] at h

theorem union_spec {t : Term} (h : «constraint?/1» (.tuple #[.atom "union", t]) = .ok Term.true) :
    ∃ ps, «constraint/1» (.tuple #[.atom "union", t]) = .ok (unionL ps) ∧
      «constraints/1» t = .ok (Term.list (ps.map CM.term)) ∧ UnionOK ps := by
  rw [«constraint?/1».eq_def] at h
  split at h
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i heq; simp at heq
  · rename_i ps a b rest heq
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and, and_true] at heq
    subst heq
    obtain ⟨p, qs, h', r', e, -, hps, oks, chain⟩ := pieces_spec h
    refine ⟨p :: qs, ?_, hps, ?_, oks, chain⟩
    · rw [«constraint/1».eq_def]
      simp only
      rw [hps]
      rfl
    · simp only [Term.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases qs with
      | nil =>
        have := hps
        rw [constraints_cons, constraints_cons] at this
        cases h1 : «constraint/1» a <;> cases h2 : «constraint/1» b <;> cases h3 : «constraints/1» rest <;>
          simp [h1, h2, h3, bind, Except.bind] at this
      | cons => simp
  · simp at h

theorem union_pieces_allows (pieces version : Term)
    (requires : «union_pieces_allows:requires/2» pieces version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_pieces_allows:ensures/2» Erlang.program.fun_table depth pieces version =
        .ok Term.true := by
  simp only [«union_pieces_allows:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hu, hv⟩ := requires
  obtain ⟨ps, hc, hps, -⟩ := union_spec hu
  obtain ⟨w, hw⟩ := version_vs hv
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «union_pieces_allows:ensures/2», hc, hw, bind, Except.bind, allows_unionL,
    some_allows_code _ w ps pieces hps, boolT_eq_boolT, beq_self_eq_true]
  rfl

theorem constraint_spec {t : Term} (h : «constraint?/1» t = .ok Term.true) :
    ∃ g, «constraint/1» t = .ok g.term ∧ ValidG g := by
  have h0 := h
  rw [«constraint?/1».eq_def] at h
  split at h
  · exact ⟨.one .empty, rfl, trivial⟩
  · obtain ⟨a, b, c, p, rfl, hp⟩ := version_pre h
    exact ⟨.one (.ver (a, b, c, p)), rfl, hp⟩
  · simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨mn, mx, im, iM, l, -, built, good, -, -⟩ := range_good h.1 h.2
    exact ⟨.one (.range l), by simpa [«constraint/1»] using built, good⟩
  · obtain ⟨ps, hc, -, ok⟩ := union_spec h0
    exact ⟨.union ps, hc, ok⟩
  · simp at h

end HexSolverLaws
