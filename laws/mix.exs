defmodule HexSolverLaws.MixProject do
  use Mix.Project

  def project do
    [
      app: :hex_solver_laws,
      version: "0.1.0",
      elixir: "~> 1.18",
      deps: deps()
    ]
  end

  defp deps do
    [
      {:hex_solver, path: ".."},
      {:lynx, "~> 0.2"}
    ]
  end
end
