defmodule HexSolver.Constraints.Range do
  @moduledoc false

  alias HexSolver.Constraints.Range

  # %Range{min: nil, max: nil} allows any version.
  # %Range{min: min, max: max, include_min: true, include_max: true}
  # when min == max is a single version.
  defstruct min: nil,
            max: nil,
            include_min: false,
            include_max: false

  def valid?(%Range{min: min, max: max, include_min: include_min, include_max: include_max}) do
    case version_compare(min, max) do
      :lt -> true
      :eq -> include_min and include_max
      :gt -> false
    end
  end

  def allows_lower?(%Range{} = left, %Range{} = right) do
    cond do
      left.min == nil ->
        right.min != nil

      right.min == nil ->
        false

      true ->
        case Version.compare(left.min, right.min) do
          :lt -> true
          :gt -> false
          :eq -> left.include_min and not right.include_min
        end
    end
  end

  def allows_higher?(%Range{} = left, %Range{} = right) do
    cond do
      left.max == nil ->
        right.max != nil

      right.max == nil ->
        false

      true ->
        case Version.compare(left.max, right.max) do
          :lt -> false
          :gt -> true
          :eq -> left.include_max and not right.include_max
        end
    end
  end

  def strictly_lower?(%Elixir.Version{} = left, %Elixir.Version{} = right) do
    Version.compare(left, right) == :lt
  end

  def strictly_lower?(%Range{} = range, %Elixir.Version{} = version) do
    range.max != nil and Version.compare(range.max, version) == :lt
  end

  def strictly_lower?(%Elixir.Version{} = version, %Range{} = range) do
    range.min != nil and Version.compare(version, range.min) == :lt
  end

  def strictly_lower?(%Range{} = left, %Range{} = right) do
    if left.max == nil or right.min == nil do
      false
    else
      case Version.compare(left.max, right.min) do
        :lt -> true
        :gt -> false
        :eq -> not left.include_max or not right.include_min
      end
    end
  end

  def strictly_higher?(left, right) do
    strictly_lower?(right, left)
  end

  def single_version?(%Range{min: min, max: max, include_min: true, include_max: true}) do
    min == max
  end

  def single_version?(%Range{}) do
    false
  end

  def normalize(%Range{min: version, max: version, include_min: true, include_max: true})
      when version != nil,
      do: version

  def normalize(%Range{} = range), do: range
  def normalize(%Elixir.Version{} = version), do: version

  def version_compare(nil, _right), do: :lt
  def version_compare(_left, nil), do: :lt
  def version_compare(left, right), do: Version.compare(left, right)

  defimpl String.Chars do
    defdelegate to_string(range), to: HexSolver.Constraint
  end

  defimpl Inspect do
    def inspect(range, _opts) do
      "#Range<#{HexSolver.Constraint.to_string(range)}>"
    end
  end
end
