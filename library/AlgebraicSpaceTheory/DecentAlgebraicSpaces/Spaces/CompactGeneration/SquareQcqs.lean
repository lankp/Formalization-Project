/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CompactGeneration/SquareQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Quasi-compactness and quasi-separatedness in an elementary distinguished square

Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square of algebraic spaces and `P = U ×_W
V`.  This module gives conditions on `U`, `V`, `W` and `P` for the morphisms `U ⟶ W`, `V ⟶ W`, `P ⟶
U` and `P ⟶ V` to be quasi-compact and quasi-separated.  They hold in the squares of the induction
principle (Stacks 08GP).

## Main results

* `AlgebraicGeometry.Space.mono_edsOpenHom`, `AlgebraicGeometry.Space.mono_edsSnd`: the morphisms
  `U ⟶ W` and `P ⟶ V` are monomorphisms.
* `AlgebraicGeometry.Space.isQuasiCompact_edsOpenHom`, `isQuasiCompact_edsEtaleHom`,
  `isQuasiCompact_edsFst` and `isQuasiCompact_edsSnd`: quasi-compactness.
* `AlgebraicGeometry.Space.isQuasiSeparated_edsOpenHom`, `isQuasiSeparated_edsEtaleHom`,
  `isQuasiSeparated_edsFst` and `isQuasiSeparated_edsSnd`: quasi-separatedness.

## References

* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The open immersion of an elementary distinguished square is a monomorphism of presheaves. -/
instance mono_edsOpenHom_hom : Mono (edsOpenHom B S hS hsq).hom :=
  inferInstanceAs (Mono Uo.ι)

/-- The open immersion of an elementary distinguished square is a monomorphism. -/
instance mono_edsOpenHom : Mono (edsOpenHom B S hS hsq) :=
  (ObjectProperty.ι _).mono_of_mono_map (mono_edsOpenHom_hom B S hS hsq)

/-- The base change `P ⟶ V` of the open immersion is a monomorphism of presheaves. -/
instance mono_edsSnd_hom : Mono (edsSnd B S hS hsq).hom :=
  inferInstanceAs (Mono (pullback.snd (edsOpenHom B S hS hsq).hom (edsEtaleHom B S hS hsq).hom))

/-- The base change `P ⟶ V` of the open immersion is a monomorphism. -/
instance mono_edsSnd : Mono (edsSnd B S hS hsq) :=
  (ObjectProperty.ι _).mono_of_mono_map (mono_edsSnd_hom B S hS hsq)

/-- The open immersion of an elementary distinguished square is quasi-separated. -/
theorem isQuasiSeparated_edsOpenHom : IsQuasiSeparated B S hS (edsOpenHom B S hS hsq).hom :=
  isQuasiSeparated_of_mono B S hS _ inferInstance

/-- The base change `P ⟶ V` of the open immersion is quasi-separated. -/
theorem isQuasiSeparated_edsSnd : IsQuasiSeparated B S hS (edsSnd B S hS hsq).hom :=
  isQuasiSeparated_of_mono B S hS _ inferInstance

variable {hsq}

/-- The étale morphism of the square is quasi-separated if `V` is. -/
theorem isQuasiSeparated_edsEtaleHom (hVqs : IsAbsolutelyQuasiSeparated B S hS V) :
    IsQuasiSeparated B S hS (edsEtaleHom B S hS hsq).hom :=
  isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hsq.isAlgebraicSpace hVqs _

/-- The projection `P ⟶ U` is quasi-separated if `V` is. -/
theorem isQuasiSeparated_edsFst (hVqs : IsAbsolutelyQuasiSeparated B S hS V) :
    IsQuasiSeparated B S hS (edsFst B S hS hsq).hom :=
  isQuasiSeparated_of_isPullback B S hS
    (Functor.map_isPullback (ObjectProperty.ι _) (isPullback_edsInter B S hS hsq)).flip
    (isQuasiSeparated_edsEtaleHom (hsq := hsq) B S hS hVqs)

/-- The open subspace of the square is quasi-separated if `W` is. -/
theorem isAbsolutelyQuasiSeparated_edsOpen (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1) :
    IsAbsolutelyQuasiSeparated B S hS (edsOpen B S hS hsq).1 :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS (edsOpen B S hS hsq).2 hWqs
    (isQuasiSeparated_edsOpenHom B S hS hsq)

/-- The open immersion of the square is quasi-compact if `U` is quasi-compact and `W` is
quasi-separated. -/
theorem isQuasiCompact_edsOpenHom (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor) :
    IsQuasiCompact B S hS (edsOpenHom B S hS hsq).hom :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS W.2 hWqs hUqc _

/-- The étale morphism of the square is quasi-compact if `V` is quasi-compact and `W` is
quasi-separated. -/
theorem isQuasiCompact_edsEtaleHom (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hVqc : IsQuasiCompactSpace B S hS V) :
    IsQuasiCompact B S hS (edsEtaleHom B S hS hsq).hom :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS W.2 hWqs hVqc _

/-- The projection `P ⟶ V` is quasi-compact if `P` is quasi-compact and `V` quasi-separated. -/
theorem isQuasiCompact_edsSnd (hVqs : IsAbsolutelyQuasiSeparated B S hS V)
    (hPqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1) :
    IsQuasiCompact B S hS (edsSnd B S hS hsq).hom :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS hsq.isAlgebraicSpace hVqs hPqc _

/-- The projection `P ⟶ U` is quasi-compact if `P` is quasi-compact and `W` quasi-separated. -/
theorem isQuasiCompact_edsFst (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hPqc : IsQuasiCompactSpace B S hS (edsInter B S hS hsq).1) :
    IsQuasiCompact B S hS (edsFst B S hS hsq).hom :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS (edsOpen B S hS hsq).2
    (isAbsolutelyQuasiSeparated_edsOpen B S hS hWqs) hPqc _

end AlgebraicGeometry.Space

end
