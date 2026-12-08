defmodule HexSolver.Constraints.Union do
  @moduledoc false

  # We will always work under the following assumptions for unions:
  # * Minimum of two elements
  # * Only %Range{} and %Version{}, no %Empty{}
  # * No "any range" (%Range{min: nil, max: nil})
  # * Elements are in the canonical form of Range.normalize/1
  # * Elements sorted by their minimum version
  # * Ranges do not overlap and at least one version lies between two
  #   consecutive elements, so they can't be merged

  defstruct ranges: []

  defimpl String.Chars do
    defdelegate to_string(union), to: HexSolver.Constraint
  end

  defimpl Inspect do
    def inspect(union, _opts) do
      "#Union<#{HexSolver.Constraint.to_string(union)}>"
    end
  end
end
