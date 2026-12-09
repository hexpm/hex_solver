defmodule HexSolver.Constraints.Empty do
  @moduledoc false

  defstruct []

  defimpl String.Chars do
    defdelegate to_string(empty), to: HexSolver.Constraint
  end

  defimpl Inspect do
    def inspect(_, _opts) do
      "#Empty<>"
    end
  end
end
