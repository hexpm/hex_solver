module

public import Lynx
public import HexSolverLaws.Differences
public import HexSolverLaws.Sort

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.union/2` on constraints of any type, through `union/1`.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

open Elixir.HexSolver in
theorem compare_piece (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) :
    ∃ o, Constraint.«compare/2» p.term q.term = .ok (ordAtom o) := by
  cases p <;> simp [isPiece] at hp <;> cases q <;> simp [isPiece] at hq
  · rename_i a b
    refine ⟨vc a b, ?_⟩
    rw [Constraint.«compare/2».eq_def]
    hs_maps
    simp only [CM.term, elixir_compare]
  · rename_i a r
    obtain ⟨lo, hi, il, ih⟩ := r
    obtain ⟨a1, a2, a3, a4⟩ := a
    rw [Constraint.«compare/2».eq_def]
    hs_maps
    cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
      simp only [exact_boolT_true, guard_ok_boolT] <;> (repeat' split) <;> simp_all
    all_goals first
      | exact ⟨.lt, rfl⟩
      | exact ⟨.eq, rfl⟩
      | exact ⟨.gt, rfl⟩
      | (hs_gen <;> simp_all)
  · exact ⟨_, compare_version_code _ _⟩
  · exact ⟨_, compare_code _ _⟩

/-- The terms of pieces. -/
def PieceT (t : Term) : Prop := ∃ c, isPiece c = true ∧ t = c.term

theorem cmp_ok : CmpOK cmpFun PieceT := by
  intro n x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
  subst hx hy
  obtain ⟨o, ho⟩ := compare_piece p q hp hq
  refine ⟨o == .lt || o == .eq, ?_⟩
  have : (DT n).pure cmpFun #[p.term, q.term] = Elixir.HexSolver.Constraint.«-union/1-fun-1-/2» p.term q.term := by
    cases n <;> rfl
  rw [this, Elixir.HexSolver.Constraint.«-union/1-fun-1-/2», ho]
  cases o <;> simp [ordAtom, Term.isMember]

/-- The pieces `flatten/1` makes of a constraint. -/
def flatG : GM → List CM
  | .one .empty => []
  | .one c => [c]
  | .union ps => ps

theorem flatten_fun (n : Nat) (t : Term) :
    (DT n).pure (.function false "Elixir.HexSolver.Constraint" "-flatten/1-fun-0-" 1 #[]) #[t] =
      Elixir.HexSolver.Constraint.«-flatten/1-fun-0-/1» t := by
  cases n <;> rfl

theorem flatten_one (g : GM) (hg : ValidG g) :
    Elixir.HexSolver.Constraint.«-flatten/1-fun-0-/1» g.term = .ok (Term.list ((flatG g).map CM.term)) := by
  match g, hg with
  | .one .empty, _ => simp [Elixir.HexSolver.Constraint.«-flatten/1-fun-0-/1», Term.getMapKeys, flatG]
  | .one (.ver v), _ => simp [Elixir.HexSolver.Constraint.«-flatten/1-fun-0-/1», Term.getMapKeys, flatG]
  | .one (.range r), _ => simp [Elixir.HexSolver.Constraint.«-flatten/1-fun-0-/1», Term.getMapKeys, flatG]
  | .union ps, _ => simp [Elixir.HexSolver.Constraint.«-flatten/1-fun-0-/1», Term.getMapKeys, flatG]

open Elixir.HexSolver in
theorem flatten_code (n : Nat) : ∀ (gs : List GM), (∀ g ∈ gs, ValidG g) →
    Elixir.Enum.«flat_map_list/2» (DT n) (Term.list (gs.map GM.term))
        (.function false "Elixir.HexSolver.Constraint" "-flatten/1-fun-0-" 1 #[]) =
      .ok (Term.list ((gs.flatMap flatG).map CM.term))
  | [], _ => by simp [Elixir.Enum.«flat_map_list/2»]
  | g :: gs, hv => by
    have ih := flatten_code n gs (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    rw [Elixir.Enum.«flat_map_list/2».eq_def, List.flatMap_cons, List.map_append]
    simp only [List.map_cons, flatten_fun, flatten_one g (hv g List.mem_cons_self), bind, Except.bind]
    generalize flatG g = fs
    match fs with
    | [] => simpa using ih
    | [c] => simp [ih]
    | a :: b :: rest =>
      have := append_list ((a :: b :: rest).map CM.term) ((gs.flatMap flatG).map CM.term)
      simp only [List.map_cons] at this ⊢
      simp [ih, this]

/-! ### `union/2` on two pieces -/

open Elixir.HexSolver in
theorem union_ver_ver_code (D : Dispatcher) (w x : VS) :
    Constraint.«union/2» D w.term x.term =
      if allowsC (.ver x) w then .ok x.term
      else Constraint.«union/1» D (Term.list [w.term, x.term]) := by
  have := constraint_allows_code D (.ver x) w
  simp only [Constraint.«union/2»]
  hs_maps
  simp only [CM.term] at this
  simp only [this]
  cases allowsC (.ver x) w <;> simp

open Elixir.HexSolver in
theorem union_ver_range_code (D : Dispatcher) (w : VS) (r : RM) :
    Constraint.«union/2» D w.term r.term =
      if allowsR r w then .ok r.term
      else if exB (bterm r.lo) w.term then .ok r.minTerm
      else if exB (bterm r.hi) w.term then .ok r.maxTerm
      else Constraint.«union/1» D (Term.list [w.term, r.term]) := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp only [allows_code, exact_code]
  obtain ⟨lo, hi, il, ih⟩ := r
  cases allowsR ⟨lo, hi, il, ih⟩ w <;> cases exB (bterm lo) w.term <;> cases exB (bterm hi) w.term <;>
    simp [Term.isMember, Erlang.erlang.«is_map/1», Erlang.maps.«update/3», Term.mapPut]

/-- `allows_any?/2` on two pieces. -/
def anyP : CM → CM → Bool
  | .range l, .range r => anyR l r
  | .range l, .ver x => allowsR l x
  | .ver w, c => allowsC c w
  | _, _ => false

/-- `union/2` on two pieces that overlap or are adjacent. -/
def mergeP : CM → CM → CM
  | .range l, .range r => .range (unionR l r)
  | .range l, .ver x =>
    if allowsR l x then .range l
    else if exB (bterm l.lo) x.term then .range { l with il := true }
    else .range { l with ih := true }
  | .ver w, .range r =>
    if allowsR r w then .range r
    else if exB (bterm r.lo) w.term then .range { r with il := true }
    else .range { r with ih := true }
  | .ver _, .ver x => .ver x
  | c, _ => c

open Elixir.HexSolver in
theorem anyP_code (D : Dispatcher) (p c : CM) (hp : isPiece p = true) (hc : isPiece c = true) :
    Constraint.«allows_any?/2» D p.term c.term = .ok (boolT (anyP p c)) := by
  cases p <;> simp [isPiece] at hp <;> cases c <;> simp [isPiece] at hc
  · rename_i w x
    rw [Constraint.«allows_any?/2».eq_def]
    hs_maps
    simp [constraint_allows_code D (.ver x) w, anyP]
  · rename_i w r
    rw [Constraint.«allows_any?/2».eq_def]
    hs_maps
    simp [constraint_allows_code D (.range r) w, anyP]
  · rename_i l x
    rw [Constraint.«allows_any?/2».eq_def]
    hs_maps
    simp [allows_code, anyP]
  · exact any_code D _ _

theorem exB_of_vc (a b : VS) (pa : PreOK a.2.2.2) (pb : PreOK b.2.2.2) (h : vc a b = .eq) :
    exB a.term b.term = true := by
  have e1 := ver_exact a b pa pb
  rw [exact_code, h] at e1
  simpa using e1

theorem adj_touch (l r : RM) (lc : canonR l = true) (rc : canonR r = true) (h : adjR l r = true) :
    touchR l r = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;> simp_all [adjR, touchR, touchHi, oeqB, canonR]

theorem hi_exB (l : RM) (x : VS) (hp : bok l.hi) (px : PreOK x.2.2.2) (h : oeqB l.hi (some x) = true) :
    exB (bterm l.hi) x.term = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  cases hi with
  | none => simp [oeqB] at h
  | some a => exact exB_of_vc a x hp px (by simpa [oeqB] using h)

theorem lo_exB (r : RM) (w : VS) (hp : bok r.lo) (pw : PreOK w.2.2.2) (h : oeqB (some w) r.lo = true) :
    exB (bterm r.lo) w.term = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo with
  | none => simp [oeqB] at h
  | some a => exact exB_of_vc a w hp pw (vc_eq_symm (by simpa [oeqB] using h))

open Elixir.HexSolver in
theorem union_merge_code (D : Dispatcher) (p c : CM) (hp : PieceG p) (hc : PieceG c)
    (m : (anyP p c || adjR (toR p) (toR c)) = true) : Constraint.«union/2» D p.term c.term = .ok (mergeP p c).term := by
  obtain ⟨pp, ap, vp⟩ := hp
  obtain ⟨pc, ac, vc'⟩ := hc
  cases p <;> simp [isPiece] at pp <;> cases c <;> simp [isPiece] at pc
  · rename_i w x
    rw [union_ver_ver_code]
    have : allowsC (.ver x) w = true := by
      simpa [anyP, adjR, toR, pointR] using m
    simp [this, mergeP]
  · rename_i w r
    rw [union_ver_range_code]
    simp only [mergeP]
    by_cases a : allowsR r w = true
    · simp [a]
    · have e : exB (bterm r.lo) w.term = true := by
        simp only [anyP, allowsC, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
        exact lo_exB r w ac.2.1 ap m.1
      simp [a, e]
  · rename_i l x
    rw [union_version_code]
    simp only [mergeP]
    by_cases a : allowsR l x = true
    · simp [a]
    · simp only [a, Bool.false_eq_true, ite_false]
      by_cases e : exB (bterm l.lo) x.term = true
      · simp [e]
      · have e2 : exB (bterm l.hi) x.term = true := by
          simp only [anyP, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
          exact hi_exB l x ap.2.2 ac m.1
        simp [e, e2]
  · rename_i l r
    simp only [anyP, toR] at m
    have h : (anyR l r || touchR l r) = true := by
      cases ha : anyR l r
      · simp only [ha, Bool.false_or] at m ⊢
        exact adj_touch l r ap.1 ac.1 m
      · rfl
    exact union_code D l r h

theorem vc_eq_trans (w x v : VS) (e : vc x w = .eq) : (vc x v == .eq) = (vc w v == .eq) := by
  hs_keys [w.key, x.key, v.key]
  revert e
  hs_rank
  intro e
  rw [e]

theorem lo_some {r : RM} {w : VS} (h : exB (bterm r.lo) w.term = true) : ∃ a, r.lo = some a ∧ vc a w = .eq := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo with
  | none => simp [nil_exB] at h
  | some a => exact ⟨a, rfl, exB_vc h⟩

theorem hi_some {r : RM} {w : VS} (h : exB (bterm r.hi) w.term = true) : ∃ a, r.hi = some a ∧ vc a w = .eq := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases hi with
  | none => simp [nil_exB] at h
  | some a => exact ⟨a, rfl, exB_vc h⟩

theorem merge_model (p c : CM) (hp : PieceG p) (hc : PieceG c) (m : (anyP p c || adjR (toR p) (toR c)) = true)
    (v : VS) : allowsC (mergeP p c) v = (allowsC p v || allowsC c v) := by
  obtain ⟨pp, ap, vp⟩ := hp
  obtain ⟨pc, ac, vc'⟩ := hc
  cases p <;> simp [isPiece] at pp <;> cases c <;> simp [isPiece] at pc
  · rename_i w x
    have e : vc x w = .eq := by simpa [anyP, adjR, toR, pointR, allowsC] using m
    simp only [mergeP, allowsC]
    rw [vc_eq_trans w x v e]
    simp
  · rename_i w r
    simp only [mergeP]
    by_cases a : allowsR r w = true
    · simp only [a, ite_true, allowsC]
      rw [Bool.or_comm, vc_beq_comm, version_allowed r w v a]
    · have e : exB (bterm r.lo) w.term = true := by
        simp only [anyP, allowsC, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
        exact lo_exB r w ac.2.1 ap m.1
      obtain ⟨y, hy, ey⟩ := lo_some e
      simp only [a, e, Bool.false_eq_true, ite_false, ite_true, allowsC]
      rw [version_min r y w v vc' (by simpa using a) hy ey, vc_beq_comm]
      simp [Bool.or_comm]
  · rename_i l x
    simp only [mergeP]
    by_cases a : allowsR l x = true
    · simp only [a, ite_true, allowsC]
      rw [vc_beq_comm, version_allowed l x v a]
    · simp only [a, Bool.false_eq_true, ite_false, allowsC]
      by_cases e : exB (bterm l.lo) x.term = true
      · obtain ⟨y, hy, ey⟩ := lo_some e
        simp only [e, ite_true]
        rw [version_min l y x v vp (by simpa using a) hy ey, vc_beq_comm]
      · have e2 : exB (bterm l.hi) x.term = true := by
          simp only [anyP, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
          exact hi_exB l x ap.2.2 ac m.1
        obtain ⟨y, hy, ey⟩ := hi_some e2
        simp only [e, Bool.false_eq_true, ite_false]
        rw [version_max l y x v vp (by simpa using a) hy ey, vc_beq_comm]
  · rename_i l r
    simp only [anyP, toR] at m
    have h : (anyR l r || touchR l r) = true := by
      cases ha : anyR l r
      · simp only [ha, Bool.false_or] at m ⊢
        exact adj_touch l r ap.1 ac.1 m
      · rfl
    exact union_model l r v vp vc' h

theorem canonB_ite (c : Bool) (a b : RM) (ha : canonR a = true) (hb : canonR b = true) :
    canonB (if c then a else b).lo (if c then a else b).il = true ∧
      canonB (if c then a else b).hi (if c then a else b).ih = true := by
  rw [canonR_iff, Bool.and_eq_true] at ha hb
  cases c
  · exact hb
  · exact ha

theorem merge_good (p c : CM) (hp : PieceG p) (hc : PieceG c) (m : (anyP p c || adjR (toR p) (toR c)) = true) :
    PieceG (mergeP p c) := by
  obtain ⟨pp, ap, vp⟩ := hp
  obtain ⟨pc, ac, vc'⟩ := hc
  cases p <;> simp [isPiece] at pp <;> cases c <;> simp [isPiece] at pc
  · exact ⟨rfl, ac, vc'⟩
  · rename_i w r
    simp only [mergeP]
    by_cases a : allowsR r w = true
    · simp only [a, ite_true]; exact ⟨rfl, ac, vc'⟩
    · have e : exB (bterm r.lo) w.term = true := by
        simp only [anyP, allowsC, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
        exact lo_exB r w ac.2.1 ap m.1
      obtain ⟨y, hy, -⟩ := lo_some e
      simp only [a, e, Bool.false_eq_true, ite_false, ite_true]
      refine ⟨rfl, ⟨?_, ac.2.1, ac.2.2⟩, valid_min r vc'⟩
      have := ac.1
      obtain ⟨lo, hi, il, ih⟩ := r
      simp only at hy
      subst hy
      simpa [canonR] using this
  · rename_i l x
    simp only [mergeP]
    by_cases a : allowsR l x = true
    · simp only [a, ite_true]; exact ⟨rfl, ap, vp⟩
    · simp only [a, Bool.false_eq_true, ite_false]
      by_cases e : exB (bterm l.lo) x.term = true
      · obtain ⟨y, hy, -⟩ := lo_some e
        simp only [e, ite_true]
        refine ⟨rfl, ⟨?_, ap.2.1, ap.2.2⟩, valid_min l vp⟩
        have := ap.1
        obtain ⟨lo, hi, il, ih⟩ := l
        simp only at hy
        subst hy
        simpa [canonR] using this
      · have e2 : exB (bterm l.hi) x.term = true := by
          simp only [anyP, a, Bool.false_or, adjR, toR, pointR, Bool.and_eq_true] at m
          exact hi_exB l x ap.2.2 ac m.1
        obtain ⟨y, hy, -⟩ := hi_some e2
        simp only [e, Bool.false_eq_true, ite_false]
        refine ⟨rfl, ⟨?_, ap.2.1, ap.2.2⟩, valid_max l vp⟩
        have := ap.1
        obtain ⟨lo, hi, il, ih⟩ := l
        simp only at hy
        subst hy
        simpa [canonR] using this
  · rename_i l r
    refine ⟨rfl, ⟨?_, ?_, ?_⟩, unionR_valid l r vp vc'⟩
    · have c1 := (canonB_ite (alower l r) l r ap.1 ac.1).1
      have c2 := (canonB_ite (ahigher l r) l r ap.1 ac.1).2
      simp only [unionR, canonR_iff, Bool.and_eq_true]
      exact ⟨c1, c2⟩
    · simp only [unionR]; split
      · exact ap.2.1
      · exact ac.2.1
    · simp only [unionR]; split
      · exact ap.2.2
      · exact ac.2.2

/-! ### The reduction of `union/1` -/

/-- One step of the reduction in `union/1`: merge with the last piece when they
overlap or are adjacent. -/
def uStep (acc : List CM) (c : CM) : List CM :=
  match acc with
  | [] => [c]
  | p :: rest => if anyP p c || adjR (toR p) (toR c) then mergeP p c :: rest else c :: p :: rest

open Elixir.HexSolver in
theorem to_range_piece (c : CM) (h : isPiece c = true) : Constraint.«to_range/1» c.term = .ok (toR c).term := by
  cases c <;> simp [isPiece] at h
  · simp [Constraint.«to_range/1», toR, pointR, Term.getMapKeys]
  · exact to_range_rm _

open Elixir.HexSolver in
theorem adjacent_code' (c d : CM) (hc : isPiece c = true) (hd : isPiece d = true) :
    Constraint.«adjacent?/2» c.term d.term = .ok (boolT (adjR (toR c) (toR d))) := by
  rw [← adjacent_code]
  simp only [Constraint.«adjacent?/2», to_range_piece c hc, to_range_piece d hd, to_range_rm]

theorem replace_head (p v : Term) (rest : Term) :
    Elixir.List.«replace_at/3» (.cons p rest) (.integer 0) v = .ok (.cons v rest) := by
  simp [Elixir.List.«replace_at/3», Elixir.List.«do_replace_at/3», Erlang.erlang.«is_list/1»,
    Erlang.erlang.«is_integer/1», Erlang.erlang.«</2»]

open Elixir.HexSolver in
theorem union_fun_code (D : Dispatcher) (c : CM) (acc : List CM) (hc : PieceG c) (hacc : ∀ p ∈ acc, PieceG p) :
    Constraint.«-union/1-fun-0-/2» D c.term (Term.list (acc.map CM.term)) =
      .ok (Term.list ((uStep acc c).map CM.term)) := by
  match acc with
  | [] => simp [Constraint.«-union/1-fun-0-/2», Elixir.List.«first/1», Elixir.List.«first/2», uStep,
      Erlang.erlang.«==/2»]
  | p :: rest =>
    have hp := hacc p List.mem_cons_self
    rw [Constraint.«-union/1-fun-0-/2»]
    simp only [List.map_cons, Elixir.List.«first/1», Elixir.List.«first/2», cons_eq_nil, bind,
      Except.bind, pure, Except.pure, Term.«false»]
    simp only [anyP_code D p c hp.1 hc.1, adjacent_code' p c hp.1 hc.1]
    simp only [uStep]
    cases ha : anyP p c
    · cases hj : adjR (toR p) (toR c)
      · simp [Erlang.erlang.«not/1»]
      · simp only [Erlang.erlang.«not/1», boolT, Bool.false_or, ite_true]
        rw [union_merge_code D p c hp hc (by simp [hj])]
        exact replace_head _ _ _
    · simp only [boolT, Bool.true_or, ite_true]
      rw [union_merge_code D p c hp hc (by simp [ha])]
      exact replace_head _ _ _

/-- The function value `union/1` reduces with. -/
@[reducible] def uFun : Term := .function false "Elixir.HexSolver.Constraint" "-union/1-fun-0-" 2 #[]

theorem union_fun (n : Nat) (x a : Term) :
    (DT (n + 1)).pure uFun #[x, a] = Elixir.HexSolver.Constraint.«-union/1-fun-0-/2» (DT n) x a := by
  rfl

theorem reduce_code (n : Nat) : ∀ (xs acc : List CM), (∀ c ∈ xs, PieceG c) → (∀ c ∈ acc, PieceG c) →
    (∀ ys : List CM, (∀ c ∈ ys, PieceG c) → ∀ c, PieceG c → ∀ p ∈ uStep ys c, PieceG p) →
    Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (DT (n + 1)) (Term.list (xs.map CM.term))
        (Term.list (acc.map CM.term)) uFun = .ok (Term.list ((xs.foldl uStep acc).map CM.term))
  | [], acc, _, _, _ => by
    have isf : Erlang.erlang.«is_function/2» uFun (.integer 2) = .ok Term.true := rfl
    rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
    simp [isf]
  | x :: xs, acc, hx, hacc, step => by
    rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
    simp only [List.map_cons, union_fun, union_fun_code (DT n) x acc (hx x List.mem_cons_self) hacc, bind,
      Except.bind, List.foldl_cons]
    exact reduce_code n xs (uStep acc x) (fun c hc => hx c (List.mem_cons_of_mem _ hc))
      (step acc hacc x (hx x List.mem_cons_self)) step

theorem uStep_good (ys : List CM) (hy : ∀ c ∈ ys, PieceG c) (c : CM) (hc : PieceG c) :
    ∀ p ∈ uStep ys c, PieceG p := by
  match ys with
  | [] => intro p hp; simp [uStep] at hp; subst hp; exact hc
  | q :: rest =>
    intro p hp
    simp only [uStep] at hp
    split at hp
    · rename_i m
      rcases List.mem_cons.mp hp with rfl | hp
      · exact merge_good q c (hy q List.mem_cons_self) hc m
      · exact hy p (List.mem_cons_of_mem _ hp)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hc
      · exact hy p hp

theorem uStep_allows (ys : List CM) (hy : ∀ c ∈ ys, PieceG c) (c : CM) (hc : PieceG c) (v : VS) :
    anyC (uStep ys c) v = (anyC ys v || allowsC c v) := by
  match ys with
  | [] => simp [uStep, anyC]
  | q :: rest =>
    simp only [uStep]
    split
    · rename_i m
      rw [anyC_cons, anyC_cons, merge_model q c (hy q List.mem_cons_self) hc m v]
      cases allowsC q v <;> cases allowsC c v <;> cases anyC rest v <;> rfl
    · rw [anyC_cons, anyC_cons]
      cases allowsC q v <;> cases allowsC c v <;> cases anyC rest v <;> rfl

theorem fold_allows : ∀ (xs acc : List CM), (∀ c ∈ xs, PieceG c) → (∀ c ∈ acc, PieceG c) → ∀ v,
    anyC (xs.foldl uStep acc) v = (anyC acc v || anyC xs v)
  | [], acc, _, _, v => by simp [anyC]
  | x :: xs, acc, hx, hacc, v => by
    rw [List.foldl_cons, fold_allows xs (uStep acc x) (fun c hc => hx c (List.mem_cons_of_mem _ hc))
      (uStep_good acc hacc x (hx x List.mem_cons_self)) v, uStep_allows acc hacc x (hx x List.mem_cons_self) v,
      anyC_cons]
    cases anyC acc v <;> cases allowsC x v <;> cases anyC xs v <;> rfl

theorem fold_good : ∀ (xs acc : List CM), (∀ c ∈ xs, PieceG c) → (∀ c ∈ acc, PieceG c) →
    ∀ c ∈ xs.foldl uStep acc, PieceG c
  | [], acc, _, hacc => by simpa using hacc
  | x :: xs, acc, hx, hacc => by
    rw [List.foldl_cons]
    exact fold_good xs (uStep acc x) (fun c hc => hx c (List.mem_cons_of_mem _ hc))
      (uStep_good acc hacc x (hx x List.mem_cons_self))

/-! ### `union/1` -/

/-- `any?/1` on a piece: the range of any version. -/
def isAnyC : CM → Bool
  | .range r => r.lo.isNone && r.hi.isNone
  | _ => false

open Elixir.HexSolver in
theorem any1_code (c : CM) (h : isPiece c = true) : Constraint.«any?/1» c.term = .ok (boolT (isAnyC c)) := by
  cases c <;> simp [isPiece] at h
  · simp [Constraint.«any?/1», Term.getMapKeys, isAnyC]
  · rename_i r
    obtain ⟨lo, hi, il, ih⟩ := r
    cases lo <;> cases hi <;> simp [Constraint.«any?/1», Term.getMapKeys, isAnyC, bterm, VS.term]

theorem any1_fun (n : Nat) (t : Term) :
    (DT n).pure (.function false "Elixir.HexSolver.Constraint" "any?" 1 #[]) #[t] =
      Elixir.HexSolver.Constraint.«any?/1» t := by
  cases n <;> rfl

theorem predicate_any (n : Nat) : ∀ (cs : List CM), (∀ c ∈ cs, isPiece c = true) →
    Elixir.Enum.«predicate_list/3» (DT n) (Term.list (cs.map CM.term)) (.atom "false")
        (.function false "Elixir.HexSolver.Constraint" "any?" 1 #[]) = .ok (boolT (cs.any isAnyC))
  | [], _ => by simp [Elixir.Enum.«predicate_list/3»]
  | c :: cs, h => by
    have ih := predicate_any n cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Elixir.Enum.«predicate_list/3».eq_def]
    simp only [List.map_cons, any1_fun, any1_code c (h c List.mem_cons_self)]
    cases hc : isAnyC c <;>
      simp [hc, Term.isMember, Erlang.erlang.«==/2», Erlang.erlang.«not/1»] at ih ⊢ <;>
      exact ih

theorem piece_term_inj (c d : CM) (hc : isPiece c = true) (hd : isPiece d = true) (h : c.term = d.term) :
    c = d := by
  cases c <;> simp [isPiece] at hc <;> cases d <;> simp [isPiece] at hd
  · rename_i a b
    obtain ⟨a1, a2, a3, a4⟩ := a
    obtain ⟨b1, b2, b3, b4⟩ := b
    simp at h
    simp_all
  · rename_i a r
    obtain ⟨lo, hi, il, ih⟩ := r
    simp at h
  · rename_i r b
    obtain ⟨lo, hi, il, ih⟩ := r
    simp at h
  · rename_i l r
    exact congrArg CM.range (rm_term_inj h)

theorem terms_cms : ∀ (out : List Term) (P : List CM), (∀ t ∈ out, t ∈ P.map CM.term) →
    ∃ cs : List CM, out = cs.map CM.term ∧ ∀ c ∈ cs, c ∈ P
  | [], _, _ => ⟨[], rfl, by simp⟩
  | t :: out, P, h => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (h t List.mem_cons_self)
    obtain ⟨cs, rfl, hcs⟩ := terms_cms out P (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨c :: cs, rfl, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd

theorem anyC_of_anyEq (cs P : List CM) (hP : ∀ c ∈ P, isPiece c = true) (hcs : ∀ c ∈ cs, c ∈ P)
    (e : AnyEq (cs.map CM.term) (P.map CM.term)) (v : VS) : anyC cs v = anyC P v := by
  simp only [anyC]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, a⟩; exact ⟨c, hcs c hc, a⟩
  · rintro ⟨c, hc, a⟩
    obtain ⟨d, hd, e'⟩ := List.mem_map.mp ((e c.term).2 (List.mem_map.mpr ⟨c, hc, rfl⟩))
    have := piece_term_inj d c (hP d (hcs d hd)) (hP c hc) e'
    subst this
    exact ⟨d, hd, a⟩

theorem valid_flat (g : GM) (hg : ValidG g) : ∀ c ∈ flatG g, PieceG c := by
  match g, hg with
  | .one .empty, _ => simp [flatG]
  | .one (.ver w), hw => intro c hc; simp [flatG] at hc; subst hc; exact ⟨rfl, hw, by simp [toR, pointR, validR, vc_refl]⟩
  | .one (.range r), hr => intro c hc; simp [flatG] at hc; subst hc; exact ⟨rfl, ⟨hr.2.1, hr.2.2.1, hr.2.2.2⟩, hr.1⟩
  | .union ps, ⟨_, oks, _⟩ =>
    intro c hc
    have g := good_toR c (oks c hc)
    exact ⟨pieceOK_isPiece (oks c hc), by
      cases c with
      | ver w => exact g.2.2.1
      | range r => exact ⟨g.2.1, g.2.2.1, g.2.2.2⟩
      | empty => exact (oks _ hc).elim
      | any => exact (oks _ hc).elim, g.1⟩

theorem allows_flat (g : GM) (v : VS) : anyC (flatG g) v = allowsG g v := by
  match g with
  | .one .empty => rfl
  | .one (.ver w) => simp [flatG, anyC, allowsG]
  | .one (.range r) => simp [flatG, anyC, allowsG]
  | .one .any => simp [flatG, anyC, allowsG]
  | .union ps => rfl

theorem any_flat (g : GM) (hg : ValidG g) (c : CM) (hc : c ∈ flatG g) (ha : isAnyC c = true) (v : VS) :
    allowsG g v = true := by
  match g, hg with
  | .one .empty, _ => simp [flatG] at hc
  | .one (.ver w), _ => simp [flatG] at hc; subst hc; simp [isAnyC] at ha
  | .one (.range r), _ =>
    simp [flatG] at hc; subst hc
    obtain ⟨lo, hi, il, ih⟩ := r
    simp [isAnyC] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp [allowsG, allowsC, allowsR, lowOK, highOK]
  | .union ps, ⟨_, oks, _⟩ =>
    have := oks c hc
    cases c with
    | range r => simp [isAnyC, PieceOK] at ha this; simp_all
    | ver w => simp [isAnyC] at ha
    | empty => exact this.elim
    | any => exact this.elim

open Elixir.HexSolver in
/-- `union/1` on a list of constraints, from a depth that grows with their
number of pieces. -/
theorem union1_spec (gs : List GM) (hv : ∀ g ∈ gs, ValidG g) (m : Nat)
    (hm : 3 * (gs.flatMap flatG).length + 13 ≤ m) :
    ∃ g : GM, Constraint.«union/1» (DT m) (Term.list (gs.map GM.term)) = .ok g.term ∧
      ∀ v, allowsG g v = gs.any (allowsG · v) := by
  have flat := flatten_code m gs hv
  generalize hP : gs.flatMap flatG = P at flat hm
  have good : ∀ c ∈ P, PieceG c := by
    intro c hc
    rw [← hP] at hc
    obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hc
    exact valid_flat g (hv g hg) c hcg
  have allowsP : ∀ v, anyC P v = gs.any (allowsG · v) := by
    intro v
    rw [← hP]
    simp only [anyC, List.any_flatMap]
    exact any_congr_mem gs _ _ (fun g _ => allows_flat g v)
  match P, good, allowsP, hm, hP, flat with
  | [], _, allowsP, _, _, flat =>
    refine ⟨.one .empty, ?_, fun v => by rw [← allowsP v]; rfl⟩
    simp only [Constraint.«union/1», Constraint.«flatten/1», Elixir.Enum.«flat_map/2», is_list_list, bind,
      Except.bind, pure, Except.pure]
    simp [flat, Erlang.erlang.«==/2»]
  | c :: P', good, allowsP, hm, hP, flat =>
    have pieces : ∀ x ∈ c :: P', isPiece x = true := fun x hx => (good x hx).1
    have anyq := predicate_any m (c :: P') pieces
    simp only [List.map_cons] at anyq
    cases ha : (c :: P').any isAnyC
    · obtain ⟨out, hs, ae⟩ := enum_sort PieceT cmp_ok ((c :: P').map CM.term)
        (fun t ht => by obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht; exact ⟨d, pieces d hd, rfl⟩) m
        (by simp at hm ⊢; omega)
      obtain ⟨cs, rfl, hcs⟩ := terms_cms out (c :: P') (fun t ht => (ae t).1 ht)
      have gcs : ∀ x ∈ cs, PieceG x := fun x hx => good x (hcs x hx)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have red := reduce_code m' cs [] gcs (by simp) uStep_good
      simp only [List.map_cons] at hs
      simp only [List.map_nil] at red
      have fl := fold_good cs [] gcs (by simp)
      have fl' := from_list_code (m' + 1) (cs.foldl uStep []).reverse
        (fun x hx => (fl x (List.mem_reverse.mp hx)).2.1)
      rw [List.map_reverse] at fl'
      refine ⟨fromL (cs.foldl uStep []).reverse, ?_, fun v => ?_⟩
      · simp only [Constraint.«union/1», Constraint.«flatten/1», Elixir.Enum.«flat_map/2», is_list_list, bind,
          Except.bind, pure, Except.pure]
        simp only [List.any_cons] at ha
        simp [flat, cons_eq_nil, Elixir.Enum.«any?/2», anyq, ha, Erlang.erlang.«/=/2», hs, Elixir.Enum.«reduce/3»,
          is_list_list, red, reverse_list, fl']
      · rw [allows_fromL, anyC_reverse, fold_allows cs [] gcs (by simp) v,
          anyC_of_anyEq cs (c :: P') pieces hcs ae v, ← allowsP v]
        simp [anyC]
    · refine ⟨.one .any, ?_, fun v => ?_⟩
      · simp only [Constraint.«union/1», Constraint.«flatten/1», Elixir.Enum.«flat_map/2», is_list_list, bind,
          Except.bind, pure, Except.pure]
        simp only [List.any_cons] at ha
        simp [flat, cons_eq_nil, Elixir.Enum.«any?/2», anyq, ha, Erlang.erlang.«/=/2»]
      · obtain ⟨x, hx, hax⟩ : ∃ x ∈ c :: P', isAnyC x = true := by simpa [List.any_eq_true] using ha
        rw [← hP] at hx
        obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
        simp only [allowsG, allowsC]
        symm
        exact List.any_eq_true.mpr ⟨g, hg, any_flat g (hv g hg) x hxg hax v⟩

/-! ### The clauses of `union/2` -/

open Elixir.HexSolver in
theorem union_empty_code (D : Dispatcher) (t : Term) : Constraint.«union/2» D CM.empty.term t = .ok t := by
  simp only [Constraint.«union/2»]
  hs_maps

open Elixir.HexSolver in
theorem union_ver_empty_code (D : Dispatcher) (x : VS) :
    Constraint.«union/2» D x.term CM.empty.term = Constraint.«union/1» D (Term.list [x.term, CM.empty.term]) := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp [Constraint.«allows?/2», Term.getMapKeys]

open Elixir.HexSolver in
theorem union_ver_union_code (n : Nat) (x : VS) (ps : List CM) :
    Constraint.«union/2» (DT (n + 1)) x.term (unionL ps) =
      if anyC ps x then .ok (unionL ps) else Constraint.«union/1» (DT (n + 1)) (Term.list [x.term, unionL ps]) := by
  have := allows_unionL n ps x
  simp only [Constraint.«union/2»]
  hs_maps
  simp only [this]
  cases anyC ps x <;> simp

open Elixir.HexSolver in
theorem union_range_empty_code (D : Dispatcher) (l : RM) :
    Constraint.«union/2» D l.term CM.empty.term = .ok l.term := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp

open Elixir.HexSolver in
theorem union_range_range_code (D : Dispatcher) (l r : RM) :
    Constraint.«union/2» D l.term r.term =
      if (anyR l r || touchR l r) then .ok (unionR l r).term
      else Constraint.«union/1» D (Term.list [l.term, r.term]) := by
  by_cases h : (anyR l r || touchR l r) = true
  · rw [union_code D l r h]; simp [h]
  · simp only [h, Bool.false_eq_true, ite_false]
    simp only [Constraint.«union/2»]
    hs_maps
    simp only [touch_code, any_code]
    have h' : touchR l r = false ∧ anyR l r = false := by
      cases a : anyR l r <;> cases t : touchR l r <;> simp_all
    simp [h'.1, h'.2, Erlang.erlang.«not/1»]

open Elixir.HexSolver in
theorem union_range_union_code (D : Dispatcher) (l : RM) (ps : List CM) :
    Constraint.«union/2» D l.term (unionL ps) = Constraint.«union/1» D (Term.list [l.term, unionL ps]) := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp

open Elixir.HexSolver in
theorem union_union_code (D : Dispatcher) (ps : List CM) (t : Term) :
    Constraint.«union/2» D (unionL ps) t = Constraint.«union/1» D (Term.list [unionL ps, t]) := by
  simp only [Constraint.«union/2»]
  hs_maps
  simp

/-! ### `union/2` -/

open Elixir.HexSolver in
theorem union_pair (a b : GM) (ha : ValidG a) (hb : ValidG b) (m : Nat)
    (hm : 3 * ((flatG a).length + (flatG b).length) + 13 ≤ m) :
    ∃ g : GM, Constraint.«union/1» (DT m) (Term.list [a.term, b.term]) = .ok g.term ∧
      ∀ v, allowsG g v = (allowsG a v || allowsG b v) := by
  obtain ⟨g, hg, ag⟩ := union1_spec [a, b] (by simp [ha, hb]) m (by simp; omega)
  exact ⟨g, hg, fun v => by rw [ag v]; simp⟩

/-- A version joined to a range it is allowed by or is a bound of. -/
theorem version_range (r : RM) (x : VS) (rv : validR r = true) :
    (allowsR r x = true → ∀ v, allowsR r v = ((vc x v == .eq) || allowsR r v)) ∧
    (allowsR r x = false → exB (bterm r.lo) x.term = true →
      ∀ v, allowsR { r with il := true } v = ((vc x v == .eq) || allowsR r v)) ∧
    (allowsR r x = false → exB (bterm r.hi) x.term = true →
      ∀ v, allowsR { r with ih := true } v = ((vc x v == .eq) || allowsR r v)) := by
  refine ⟨fun a v => ?_, fun a e v => ?_, fun a e v => ?_⟩
  · rw [Bool.or_comm, vc_beq_comm, version_allowed r x v a]
  · obtain ⟨y, hy, ey⟩ := lo_some e
    rw [version_min r y x v rv a hy ey, vc_beq_comm, Bool.or_comm]
  · obtain ⟨y, hy, ey⟩ := hi_some e
    rw [version_max r y x v rv a hy ey, vc_beq_comm, Bool.or_comm]

open Elixir.HexSolver in
/-- `union/2` on two constraints, from some call depth on. -/
theorem union_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«union/2» (DT (n + K)) a.term b.term = .ok g.term ∧
      ∀ v, allowsG g v = (allowsG a v || allowsG b v) := by
  refine ⟨3 * ((flatG a).length + (flatG b).length) + 14, fun n => ?_⟩
  have pair := union_pair a b ha hb (n + (3 * ((flatG a).length + (flatG b).length) + 14)) (by omega)
  match a, ha, b, hb with
  | .one .empty, _, b, _ => exact ⟨b, union_empty_code _ _, fun v => by simp [allowsG, allowsC]⟩
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.ver x), _, .one .empty, _ =>
    rw [union_ver_empty_code]
    exact pair
  | .one (.ver x), _, .one .any, hb => exact hb.elim
  | .one (.ver x), _, .one (.ver y), _ =>
    rw [union_ver_ver_code]
    by_cases e : allowsC (.ver y) x = true
    · refine ⟨.one (.ver y), by simp [e], fun v => ?_⟩
      have e' : vc y x = .eq := by simpa [allowsC] using e
      simp only [allowsG, allowsC]
      rw [vc_eq_trans x y v e']
      simp
    · simp only [e, Bool.false_eq_true, ite_false]
      exact pair
  | .one (.ver x), _, .one (.range r), hr =>
    rw [union_ver_range_code]
    obtain ⟨h1, h2, h3⟩ := version_range r x hr.1
    by_cases a : allowsR r x = true
    · exact ⟨.one (.range r), by simp [a], fun v => h1 a v⟩
    · have a' : allowsR r x = false := by simpa using a
      by_cases e : exB (bterm r.lo) x.term = true
      · exact ⟨.one (.range { r with il := true }), by simp [a', e] <;> rfl, fun v => h2 a' e v⟩
      · by_cases e2 : exB (bterm r.hi) x.term = true
        · exact ⟨.one (.range { r with ih := true }), by simp [a', e, e2] <;> rfl, fun v => h3 a' e2 v⟩
        · simp only [a', e, e2, Bool.false_eq_true, ite_false]
          exact pair
  | .one (.ver x), _, .union ps, _ =>
    rw [show n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 14) =
      (n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 13)) + 1 by omega]
    rw [show n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 14) =
      (n + (3 * ((flatG (.one (.ver x))).length + (flatG (.union ps)).length) + 13)) + 1 by omega] at pair
    rw [union_ver_union_code]
    by_cases e : anyC ps x = true
    · refine ⟨.union ps, by simp [e], fun v => ?_⟩
      simp only [allowsG, allowsC]
      by_cases ev : vc x v = .eq
      · have c := allowsG_congr (.union ps) x v ev
        simp only [allowsG] at c
        rw [← c]
        simp [e, ev]
      · simp [ev]
    · simp only [e, Bool.false_eq_true, ite_false]
      exact pair
  | .one (.range l), _, .one .empty, _ =>
    exact ⟨.one (.range l), union_range_empty_code _ l, fun v => by simp [allowsG, allowsC]⟩
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .one (.ver x), _ =>
    rw [union_version_code]
    obtain ⟨h1, h2, h3⟩ := version_range l x hl.1
    by_cases a : allowsR l x = true
    · exact ⟨.one (.range l), by simp [a], fun v => by
        simp only [allowsG, allowsC]; rw [Bool.or_comm]; exact h1 a v⟩
    · have a' : allowsR l x = false := by simpa using a
      by_cases e : exB (bterm l.lo) x.term = true
      · exact ⟨.one (.range { l with il := true }), by simp [a', e] <;> rfl, fun v => by
          simp only [allowsG, allowsC]; rw [h2 a' e v, Bool.or_comm]⟩
      · by_cases e2 : exB (bterm l.hi) x.term = true
        · exact ⟨.one (.range { l with ih := true }), by simp [a', e, e2] <;> rfl, fun v => by
            simp only [allowsG, allowsC]; rw [h3 a' e2 v, Bool.or_comm]⟩
        · simp only [a', e, e2, Bool.false_eq_true, ite_false]
          exact pair
  | .one (.range l), hl, .one (.range r), hr =>
    rw [union_range_range_code]
    by_cases m : (anyR l r || touchR l r) = true
    · exact ⟨.one (.range (unionR l r)), by simp [m], fun v => union_model l r v hl.1 hr.1 m⟩
    · simp only [m, Bool.false_eq_true, ite_false]
      exact pair
  | .one (.range l), _, .union ps, _ =>
    rw [union_range_union_code]
    exact pair
  | .union ps, _, b, _ =>
    rw [union_union_code]
    exact pair

theorem union_allows_any (left right version : Term)
    (requires : «union_allows_any:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  simp only [«union_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw⟩ := version_vs hv
  obtain ⟨K, hK⟩ := union_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «union_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

end HexSolverLaws
