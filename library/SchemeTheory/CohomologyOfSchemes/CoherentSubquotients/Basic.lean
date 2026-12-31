/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentSubquotients/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherent submodules and quotients

On a locally Noetherian scheme, quasi-coherent submodules and quotients of coherent modules are
coherent.

## Main results

* `DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi`: a quasi-coherent quotient of a
  coherent module is coherent.
* `DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono`: a quasi-coherent submodule of a
  coherent module is coherent.

## References

* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherenceCriteria
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

namespace DCAG.AlgebraicGeometry.CoherentSubquotients

/-! ### Quotients -/

/-- **Stacks 01Y1.** A quasi-coherent quotient of a coherent sheaf of modules on a locally
Noetherian scheme is coherent. -/
@[stacks 01Y1 "quasi_coherent_quotient", ega "I 9.6.4" "quotient, B = O_X"]
theorem isCoherent_of_epi {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F G : X.Modules} [hF : F.IsCoherent] [G.IsQuasicoherent]
    (f : F ⟶ G) [Epi f] : G.IsCoherent := by
  obtain ⟨σ, hσ⟩ := hF.isFiniteType.exists_localGeneratorsData
  have hepi (i : σ.I) : Epi (f.over (σ.X i)) :=
    DCAG.SheafOfModules.EpiMono.epi_over (hp := ‹Epi f›) f (σ.X i)
  let τ : G.LocalGeneratorsData.{u, u, u, u} := {
    I := σ.I, X := σ.X, coversTop := σ.coversTop
    generators := fun i => have := hepi i; (σ.generators i).ofEpi (f.over (σ.X i))
  }
  have hτ : τ.IsFiniteType := by
    constructor; intro i; dsimp [τ]
    have := hepi i
    have : (σ.generators i).IsFiniteType := hσ.isFiniteType i; infer_instance
  have : G.IsFiniteType := by constructor; exact ⟨τ, hτ⟩
  apply ((coherent_tfae X G).out 2 1).mp; exact ⟨inferInstance, inferInstance⟩

/-! ### Submodules -/

/-- **Stacks 01Y1.** A quasi-coherent submodule of a coherent sheaf of modules on a locally
Noetherian scheme is coherent. -/
@[stacks 01Y1 "quasi_coherent_submodule", ega "I 9.6.4" "submodule, B = O_X"]
theorem isCoherent_of_mono {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F G : X.Modules} [F.IsCoherent] [G.IsQuasicoherent]
    (f : G ⟶ F) [Mono f] : G.IsCoherent := by
  have := (isQuasicoherent_isFiniteType_of_isCoherent F).1
  have := (isQuasicoherent_isFiniteType_of_isCoherent F).2
  have : G.IsFiniteType := CoherentOfFiniteType.isFiniteType_of_mono_of_isQuasicoherent f
  exact isCoherent_of_isQuasicoherent_of_isFiniteType G

end DCAG.AlgebraicGeometry.CoherentSubquotients

end
