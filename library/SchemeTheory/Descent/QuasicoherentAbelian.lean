/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasicoherentAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcQuasicoherent

/-!
# Colimits of quasi-coherent modules on an affine scheme

A colimit of quasi-coherent modules on `Spec R` is quasi-coherent.

## Main results

* `DCAG.Descent.isQuasicoherent_colimit`: the statement for small colimits.
* `DCAG.Descent.isQuasicoherent_sigmaObj`: the statement for coproducts.

## References

* [Stacks Project, Tag 0GNB](https://stacks.math.columbia.edu/tag/0GNB)
* [Stacks Project, Tag 0GNC](https://stacks.math.columbia.edu/tag/0GNC)
* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Descent

variable {R : CommRingCat.{u}}

/-- The quasi-inverse of `AlgebraicGeometry.tildeEquiv` followed by $M \mapsto \widetilde{M}$ is the
inclusion of the quasi-coherent modules on `Spec R` into all modules. -/
noncomputable def tildeEquivInverseCompTilde :
    (tildeEquiv (R := R)).inverse ⋙ tilde.functor R ≅
      ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) :=
  Functor.isoWhiskerRight (tildeEquiv (R := R)).counitIso (ObjectProperty.ι _)

/-- A small colimit of quasi-coherent modules on an affine scheme is quasi-coherent. -/
lemma isQuasicoherent_colimit {J : Type u} [SmallCategory J] (D : J ⥤ (Spec R).Modules)
    [∀ j, (D.obj j).IsQuasicoherent] : (colimit D).IsQuasicoherent := by
  let D' : J ⥤ (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
    ObjectProperty.lift _ D fun _ ↦ inferInstance
  let E : J ⥤ ModuleCat.{u} R := D' ⋙ (tildeEquiv (R := R)).inverse
  have e : E ⋙ tilde.functor R ≅ D :=
    Functor.isoWhiskerLeft D' tildeEquivInverseCompTilde
  exact isQuasicoherent_of_iso (preservesColimitIso (tilde.functor R) E ≪≫
    HasColimit.isoOfNatIso e) (inferInstanceAs ((tilde.functor R).obj _).IsQuasicoherent)

/-- A coproduct of quasi-coherent modules on an affine scheme is quasi-coherent. -/
lemma isQuasicoherent_sigmaObj {ι : Type u} (M : ι → (Spec R).Modules)
    [∀ i, (M i).IsQuasicoherent] : (∐ M).IsQuasicoherent :=
  have (j : Discrete ι) : ((Discrete.functor M).obj j).IsQuasicoherent := inferInstanceAs
    (M j.as).IsQuasicoherent
  isQuasicoherent_colimit (Discrete.functor M)

end DCAG.Descent
