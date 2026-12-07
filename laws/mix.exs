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
      {:lynx, github: "josevalim/lynx", ref: "88f26c2cc842858e4eb74a0546c8af69e8e0e13d"}
    ]
  end
end
