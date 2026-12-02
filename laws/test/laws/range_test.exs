defmodule HexSolver.Constraints.RangeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias HexSolver.Constraint
  alias HexSolver.Constraints.Range

  laws "range" do
    # The laws build every version and range from their fields, so string
    # parsing, the field access errors of non-maps, and unions are never reached.
    cutoff &Elixir.Version.Parser.parse_version/1
    cutoff &Elixir.Version.InvalidVersionError.exception/1
    cutoff &:elixir_erl_pass.no_parens_remote/2
    cutoff &HexSolver.Constraints.Union.intersect/2
    cutoff &HexSolver.Constraints.Union.allows?/2
    termination_suffix &HexSolver.Constraints.Version.compare/2, ~LEAN"partial_fixpoint"

    prelude "range/prelude"
    postlude "range/postlude"

    law intersect_allows(left, right, version),
      requires: range?(left) and range?(right) and version?(version),
      expects:
        Constraint.allows?(Range.intersect(range(left), range(right)), version(version)) ==
          (Range.allows?(range(left), version(version)) and
             Range.allows?(range(right), version(version))),
      proof: ~LEAN"""
      exact HexSolverLaws.intersect_allows left right version requires
      """
  end

  def version({major, minor, patch, pre}),
    do: %Version{major: major, minor: minor, patch: patch, pre: pre}

  def range({min, max, include_min, include_max}),
    do: %Range{
      min: bound(min),
      max: bound(max),
      include_min: include_min,
      include_max: include_max
    }

  defp bound(nil), do: nil
  defp bound(version), do: version(version)

  def version?({major, minor, patch, pre}),
    do:
      non_neg_integer?(major) and non_neg_integer?(minor) and non_neg_integer?(patch) and
        pre?(pre)

  def version?(_), do: false

  def range?({min, max, include_min, include_max} = range),
    do:
      bound?(min) and bound?(max) and is_boolean(include_min) and is_boolean(include_max) and
        Range.valid?(range(range))

  def range?(_), do: false

  defp bound?(nil), do: true
  defp bound?(version), do: version?(version)

  defp pre?([]), do: true
  defp pre?([id | rest]), do: (non_neg_integer?(id) or is_binary(id)) and pre?(rest)
  defp pre?(_), do: false

  defp non_neg_integer?(value), do: is_integer(value) and value >= 0
end
