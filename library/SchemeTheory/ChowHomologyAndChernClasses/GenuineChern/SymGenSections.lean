/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/GenuineChern/SymGenSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SymSectionsBaseChange.Unit
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.SectionRing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.Divisors.ProjSaturation.IdealOfClosedSubscheme
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistSectionRing
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme

/-!
# The degree-one generator of `Sym(ℰ)` on the sections over an affine open

For a quasi-coherent module `ℰ` on a scheme `X` and an affine open `V`, the identification
`Γ(V, Sym ℰ) ≅ Sym_{Γ(X, V)}(Γ(ℰ, V))` (`DCAG.SymGraded.AffinePieces.symSectionRingEquiv`)
carries the degree-one element attached to a section `t ∈ Γ(ℰ, V)` by the generator
`ℰ ⟶ Sym¹(ℰ)` of `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra` to `ι t`.

## Main results

* `DCAG.SymGraded.AffinePieces.symmetricAlgebraGen_app_eq`: the generator on sections over an
  affine open is the sheafification unit of `ι`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.SymGraded.AffinePieces

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)

omit [E.IsQuasicoherent] in
/-- The inverse of the counit `(ℰ.val)^# ⟶ ℰ` is the sheafification unit, on sections. -/
theorem sheafificationIso_inv_app (U : X.Opens) (t : Γ(E, U)) :
    ((Scheme.Modules.sheafificationIso X E).inv.val.app (op U)) t =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) E.val)
        (op U) t := by
  have h : ((Scheme.Modules.sheafificationIso X E).hom.val.app (op U))
      (PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) E.val)
        (op U) t) = t :=
    congrArg (fun φ => PresheafOfModules.Hom.app φ (op U) t)
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.obj)).right_triangle_components E)
  conv_lhs => rw [← h]
  exact congrArg (fun φ => (φ.val.app (op U))
      (PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) E.val)
        (op U) t)) (Scheme.Modules.sheafificationIso X E).hom_inv_id

omit [E.IsQuasicoherent] in
/-- **The generator on sections**: the degree-one element attached to `t` by the generator of
`Sym(ℰ)` is the image under the sheafification unit of the sectionwise generator, `ι t`. -/
theorem symmetricAlgebraGen_app_eq (U : X.Opens) (t : Γ(E, U)) :
    ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op U)) t =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
          (PresheafOfModules.symPowInt 1 E.val)) (op U)
        (PresheafOfModules.Hom.app (PresheafOfModules.symPowIntGen E.val) (op U) t) := by
  have h1 : ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op U)) t =
      ((PresheafOfModules.symPowIntGradedAlgebra E.val).sheafifyGen (𝟙 X.ringCatSheaf.obj)
        (PresheafOfModules.symPowIntGen E.val)).val.app (op U)
        (((Scheme.Modules.sheafificationIso X E).inv.val.app (op U)) t) := rfl
  rw [h1, sheafificationIso_inv_app]
  exact DCAG.GradedAlgebra.sheafifyGen_unit _ _ _ (op U) t

end DCAG.SymGraded.AffinePieces

end
