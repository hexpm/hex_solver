defmodule HexSolver.ConstraintLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Lean checks the laws of the group for longer than ExUnit's default timeout.
  @moduletag timeout: 300_000

  import HexSolverLaws.Constraints

  alias HexSolver.Constraint
  alias HexSolver.Constraints.{Empty, Range}

  # Lean warnings fail the laws. Lynx sets these options in the translated
  # modules only, so the prelude and postlude files set warningAsError too.
  laws "constraint", options: [warningAsError: true] do
    # The laws build every version and range from their fields, so string
    # parsing is never reached.
    cutoff &Elixir.Version.Parser.parse_version/1
    cutoff &Elixir.Version.InvalidVersionError.exception/1
    # The constraint functions only enumerate lists.
    cutoff_impls Enumerable, except: [List]
    # Lean can't show that these recursions terminate.
    termination_suffix &:lists.seq_loop/4, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.mergel/2, ~LEAN"partial_fixpoint"
    termination_suffix &:lists.rmergel/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.compare/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.allows_any?/2, ~LEAN"partial_fixpoint"
    termination_suffix &HexSolver.Constraint.do_allows_any?/2, ~LEAN"partial_fixpoint"

    prelude "constraint/prelude"
    postlude ["constraint/postlude", "constraint/laws"]

    law intersect_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      ensures:
        Constraint.allows?(Constraint.intersect(range(left), range(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) and
             Constraint.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows left right version requires
      """

    law allows_any_intersect(left, right),
      requires: range?(left) and range?(right) and canonical?(left) and canonical?(right),
      ensures:
        Constraint.allows_any?(range(left), range(right)) ==
          not match?(%Empty{}, Constraint.intersect(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_intersect left right requires
      """

    law allows_all_sound(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      ensures:
        not (Constraint.allows_all?(range(left), range(right)) and
               Constraint.allows?(range(right), version(version))) or
          Constraint.allows?(range(left), version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_sound left right version requires
      """

    law allows_all_intersect(left, right),
      requires: range?(left) and range?(right) and canonical?(left) and canonical?(right),
      ensures:
        Constraint.allows_all?(range(left), range(right)) ==
          (Constraint.intersect(range(left), range(right)) == Range.normalize(range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_intersect left right requires
      """

    law union_range_allows(left, right, version),
      requires:
        range?(left) and range?(right) and version?(version) and
          (Constraint.allows_any?(range(left), range(right)) or
             edges_touch?(range(left), range(right))),
      ensures:
        Constraint.allows?(Constraint.union(range(left), range(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) or
             Constraint.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_range_allows left right version requires
      """

    law union_version_allows(left, right, version),
      requires:
        range?(left) and version?(right) and version?(version) and
          (Constraint.allows?(range(left), version(right)) or edge?(range(left), version(right))),
      ensures:
        Constraint.allows?(Constraint.union(range(left), version(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) or
             Version.compare(version(version), version(right)) == :eq),
      proof: ~LEAN"""
      exact HexSolverLaws.union_version_allows left right version requires
      """

    law union_range_valid(left, right),
      requires:
        range?(left) and range?(right) and
          (Constraint.allows_any?(range(left), range(right)) or
             edges_touch?(range(left), range(right))),
      ensures: Range.valid?(Constraint.union(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_range_valid left right requires
      """

    law union_version_valid(left, right),
      requires:
        range?(left) and canonical?(left) and version?(right) and
          (Constraint.allows?(range(left), version(right)) or edge?(range(left), version(right))),
      ensures: Range.valid?(Constraint.union(range(left), version(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_version_valid left right requires
      """

    law difference_range_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      ensures:
        Constraint.allows?(Constraint.difference(range(left), range(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) and
             not Constraint.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_range_allows left right version requires
      """

    law difference_version_allows(left, right, version),
      requires: range?(left) and version?(right) and version?(version),
      ensures:
        Constraint.allows?(Constraint.difference(range(left), version(right)), version(version)) ==
          (Constraint.allows?(range(left), version(version)) and
             Version.compare(version(version), version(right)) != :eq),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_version_allows left right version requires
      """

    law difference_range_valid(left, right),
      requires: range?(left) and range?(right) and canonical?(right),
      ensures: valid_parts?(Constraint.difference(range(left), range(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_range_valid left right requires
      """

    law compare_swap(left, right),
      requires: range?(left) and range?(right),
      ensures:
        Constraint.compare(range(left), range(right)) ==
          opposite(Constraint.compare(range(right), range(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_swap left right requires
      """

    law compare_trans(first, second, third),
      requires: range?(first) and range?(second) and range?(third),
      ensures:
        not (Constraint.compare(range(first), range(second)) != :gt and
               Constraint.compare(range(second), range(third)) != :gt) or
          Constraint.compare(range(first), range(third)) ==
            if(Constraint.compare(range(first), range(second)) == :eq,
              do: Constraint.compare(range(second), range(third)),
              else: :lt
            ),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_trans first second third requires
      """

    law strictly_lower_sound(left, right, low, high),
      requires: range?(left) and range?(right) and version?(low) and version?(high),
      ensures:
        not (Range.strictly_lower?(range(left), range(right)) and
               Constraint.allows?(range(left), version(low)) and
               Constraint.allows?(range(right), version(high))) or
          Version.compare(version(low), version(high)) == :lt,
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_sound left right low high requires
      """

    law allows_any_symmetric(left, right),
      requires: range?(left) and range?(right),
      ensures:
        Constraint.allows_any?(range(left), range(right)) ==
          Constraint.allows_any?(range(right), range(left)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_symmetric left right requires
      """

    law compare_range_version(left, right),
      requires: range?(left) and version?(right),
      ensures:
        Constraint.compare(range(left), version(right)) ==
          Constraint.compare(range(left), range({right, right, true, true})),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_range_version left right requires
      """

    # The clauses with a version return false when the version is an exclusive
    # bound of the range, as strictly_lower?(< 1.0.0, 1.0.0) does, so they only
    # imply the result for the range of that single version.
    law strictly_lower_range_version(left, right),
      requires: range?(left) and version?(right),
      ensures:
        not Range.strictly_lower?(range(left), version(right)) or
          Range.strictly_lower?(range(left), range({right, right, true, true})),
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_range_version left right requires
      """

    law strictly_lower_version_range(left, right),
      requires: version?(left) and range?(right),
      ensures:
        not Range.strictly_lower?(version(left), range(right)) or
          Range.strictly_lower?(range({left, left, true, true}), range(right)),
      proof: ~LEAN"""
      exact HexSolverLaws.strictly_lower_version_range left right requires
      """

    law union_pieces_allows(pieces, version),
      requires: constraint?({:union, pieces}) and version?(version),
      ensures:
        Constraint.allows?(constraint({:union, pieces}), version(version)) ==
          some_allows?(pieces, version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.union_pieces_allows pieces version requires
      """

    law union_list_allows(list, version),
      requires: constraints?(list) and version?(version),
      ensures:
        Constraint.allows?(Constraint.union(constraints(list)), version(version)) ==
          Enum.any?(constraints(list), &Constraint.allows?(&1, version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_list_allows list version requires
      """

    law union_list_valid(list),
      requires: constraints?(list),
      ensures: valid?(Constraint.union(constraints(list))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_list_valid list requires
      """

    law intersect_allows_any(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        Constraint.allows?(
          Constraint.intersect(constraint(left), constraint(right)),
          version(version)
        ) ==
          (Constraint.allows?(constraint(left), version(version)) and
             Constraint.allows?(constraint(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows_any left right version requires
      """

    law difference_allows_any(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        Constraint.allows?(
          Constraint.difference(constraint(left), constraint(right)),
          version(version)
        ) ==
          (Constraint.allows?(constraint(left), version(version)) and
             not Constraint.allows?(constraint(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_allows_any left right version requires
      """

    law union_allows_any(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        Constraint.allows?(
          Constraint.union(constraint(left), constraint(right)),
          version(version)
        ) ==
          (Constraint.allows?(constraint(left), version(version)) or
             Constraint.allows?(constraint(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_allows_any left right version requires
      """

    law intersect_valid(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures: valid?(Constraint.intersect(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_valid left right requires
      """

    law difference_valid(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures: valid?(Constraint.difference(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.difference_valid left right requires
      """

    law union_valid(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures: valid?(Constraint.union(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.union_valid left right requires
      """

    law allows_all_difference(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures:
        Constraint.allows_all?(constraint(left), constraint(right)) ==
          match?(%Empty{}, Constraint.difference(constraint(right), constraint(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_difference left right requires
      """

    law allows_any_intersection(left, right),
      requires:
        constraint?(left) and constraint?(right) and not (left == :empty and right == :empty),
      ensures:
        Constraint.allows_any?(constraint(left), constraint(right)) ==
          not match?(%Empty{}, Constraint.intersect(constraint(left), constraint(right))),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_intersection left right requires
      """

    law allows_all_versions(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        not (Constraint.allows_all?(constraint(left), constraint(right)) and
               Constraint.allows?(constraint(right), version(version))) or
          Constraint.allows?(constraint(left), version(version)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_versions left right version requires
      """

    law allows_all_witness(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures:
        Constraint.allows_all?(constraint(left), constraint(right)) or
          (Constraint.allows?(
             constraint(right),
             witness(Constraint.difference(constraint(right), constraint(left)))
           ) and
             not Constraint.allows?(
               constraint(left),
               witness(Constraint.difference(constraint(right), constraint(left)))
             )),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_all_witness left right requires
      """

    law allows_any_witness(left, right),
      requires:
        constraint?(left) and constraint?(right) and not (left == :empty and right == :empty),
      ensures:
        not Constraint.allows_any?(constraint(left), constraint(right)) or
          (Constraint.allows?(
             constraint(left),
             witness(Constraint.intersect(constraint(left), constraint(right)))
           ) and
             Constraint.allows?(
               constraint(right),
               witness(Constraint.intersect(constraint(left), constraint(right)))
             )),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_witness left right requires
      """

    law allows_any_versions(left, right, version),
      requires: constraint?(left) and constraint?(right) and version?(version),
      ensures:
        not (Constraint.allows?(constraint(left), version(version)) and
               Constraint.allows?(constraint(right), version(version))) or
          Constraint.allows_any?(constraint(left), constraint(right)),
      proof: ~LEAN"""
      exact HexSolverLaws.allows_any_versions left right version requires
      """

    law empty_witness(value),
      requires: constraint?(value),
      ensures:
        Constraint.empty?(constraint(value)) or
          Constraint.allows?(constraint(value), witness(constraint(value))),
      proof: ~LEAN"""
      exact HexSolverLaws.empty_witness value requires
      """

    law any_gap(value),
      requires: constraint?(value),
      ensures:
        Constraint.any?(constraint(value)) or
          not Constraint.allows?(constraint(value), gap(constraint(value))),
      proof: ~LEAN"""
      exact HexSolverLaws.any_gap value requires
      """

    law same_versions_equal(left, right),
      requires: constraint?(left) and constraint?(right),
      ensures:
        not (Constraint.allows_all?(constraint(left), constraint(right)) and
               Constraint.allows_all?(constraint(right), constraint(left))) or
          constraint(left) == constraint(right),
      proof: ~LEAN"""
      exact HexSolverLaws.same_versions_equal left right requires
      """

    law compare_swap_constraints(left, right),
      requires: constraint?(left) and constraint?(right) and left != :empty and right != :empty,
      ensures:
        Constraint.compare(constraint(left), constraint(right)) ==
          opposite(Constraint.compare(constraint(right), constraint(left))),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_swap_constraints left right requires
      """

    law compare_trans_constraints(first, second, third),
      requires:
        constraint?(first) and constraint?(second) and constraint?(third) and first != :empty and
          second != :empty and third != :empty,
      ensures:
        not (Constraint.compare(constraint(first), constraint(second)) != :gt and
               Constraint.compare(constraint(second), constraint(third)) != :gt) or
          Constraint.compare(constraint(first), constraint(third)) ==
            if(Constraint.compare(constraint(first), constraint(second)) == :eq,
              do: Constraint.compare(constraint(second), constraint(third)),
              else: :lt
            ),
      proof: ~LEAN"""
      exact HexSolverLaws.compare_trans_constraints first second third requires
      """
  end
end
