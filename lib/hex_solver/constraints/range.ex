defmodule HexSolver.Constraints.Range do
  @moduledoc false

  # %Range{min: nil, max: nil} allows any version.
  # %Range{min: min, max: max, include_min: true, include_max: true}
  # when min == max is a single version.
  defstruct min: nil,
            max: nil,
            include_min: false,
            include_max: false

  defimpl String.Chars do
    defdelegate to_string(range), to: HexSolver.Constraint
  end

  defimpl Inspect do
    def inspect(range, _opts) do
      "#Range<#{HexSolver.Constraint.to_string(range)}>"
    end
  end
end
