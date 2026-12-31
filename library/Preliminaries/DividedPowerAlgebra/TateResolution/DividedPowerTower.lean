/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/DividedPowerTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence

/-!
# Set-variable extensions of graded algebras with divided powers

The extension by a set of variables of one degree, with its universal property, for bundled graded
algebras with divided powers.

## Main results

* `DividedPowers.TateResolution.exists_setVariableExtension_bundled`: the extension exists.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

section Bundled

variable {R : Type u} [CommRing R]

/-- For every set $J$ and every $d > 0$ there is an extension $C$ of $A$ by variables $T_j$, $j \in
J$, of degree $d$, and homomorphisms $A \to D$ extend uniquely to $C$ with prescribed images of
degree $d$ of the $T_j$. The universe of $C$ includes that of the targets $D$. -/
theorem exists_setVariableExtension_bundled
    (A : GradedDPAlgebra.{u, max u v z} R) (J : Type v) (d : ℕ) (hd : 0 < d) :
    ∃ (C : GradedDPAlgebra.{u, max u v z} R) (ι : GradedDPHom A C) (T : J → C.carrier),
      IsSetVariableExtension A.grade A.gamma C.grade C.gamma ι.hom T d hd ∧
      ∀ (D : GradedDPAlgebra.{u, z} R) (g : GradedDPHom A D) (t : J → D.carrier),
        (∀ j : J, t j ∈ D.grade d) →
        ∃! F : GradedDPHom C D,
          (∀ a : A.carrier, F.hom (ι.hom a) = g.hom a) ∧ (∀ j : J, F.hom (T j) = t j) := by
  obtain ⟨C, ringC, algebraC, Cᵢ, gradedC, strictC, δ, ι, T, hinj, hgrade, hdpow, hgen,
    hfin, hsucc, hup⟩ :=
    exists_setVariableDividedPowerExtension.{u, max u v z, v, z} A.grade A.gamma J
      (fun _ ↦ d) (fun _ ↦ hd)
  let _ : Ring C := ringC
  let _ : Algebra R C := algebraC
  let _ : GradedAlgebra Cᵢ := gradedC
  let _ : IsStrictlyGradedComm Cᵢ := strictC
  let C₀ : GradedDPAlgebra.{u, max u v z} R := ⟨C, ringC, algebraC, Cᵢ, gradedC, strictC, δ⟩
  refine ⟨C₀, ⟨ι, hgrade, hdpow⟩, T, ⟨hinj, hgrade, hdpow, hgen, hfin, ?_⟩, ?_⟩
  · exact fun S j hj ↦ (hsucc S j hj).imp fun _ h ↦ h.2
  intro D g t ht
  obtain ⟨F, hF, hFuniq⟩ := hup (D := D.carrier) D.grade D.gamma g.hom t g.map_grade
    g.map_dpow ht
  refine ⟨⟨F, hF.2.2.1, hF.2.2.2⟩, ⟨hF.1, hF.2.1⟩, ?_⟩
  intro F' hF'
  exact GradedDPHom.ext (hFuniq F'.hom ⟨hF'.1, hF'.2, F'.map_grade, F'.map_dpow⟩)

end Bundled

end DividedPowers.TateResolution
