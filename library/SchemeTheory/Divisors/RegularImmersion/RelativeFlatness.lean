/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/RelativeFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.QuasiRegular
public import SchemeTheory.Divisors.AlgebraicGeometry.RegularImmersion.Basic
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.FlatBaseChangeAndLocalConverse
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf

/-!
# Flatness at a point of a relative quasi-regular immersion

Let `f : X ⟶ S` be a morphism of schemes and `i : Z ⟶ X` a relative quasi-regular immersion
over `S`.  At a point of the image of `i` whose local ring on `X` is Noetherian, `f` is flat.

## References

* [Stacks Project, Tag 063T](https://stacks.math.columbia.edu/tag/063T)
* [Stacks Project, Tag 063G](https://stacks.math.columbia.edu/tag/063G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.AlgebraicGeometry.RegularIdealSheaf
open DCAG.RingTheory RingedSpaceModuleAdjunction
open scoped TensorProduct Pointwise
open DCAG.RingedSpace

universe u

namespace AlgebraicGeometry

/-! ### The defining ideal near a point of the immersed scheme -/

/-- Every point of the image of a morphism of schemes lies in the support of the quotient of the
structure sheaf by the defining ideal of that morphism:  the unit section does not vanish
there. -/
theorem mem_idealQuotientSupport_definingIdealOfHom {Z X : Scheme.{u}} (i : Z ⟶ X) (z : Z) :
    i z ∈ idealQuotientSupport X.toRingedSpace (definingIdealOfHom i) := by
  let J := definingIdealOfHom i
  let φ := SheafOfModules.unitToPushforwardObjUnit (structureSheafHom i.toLRSHom.toShHom)
  have hzero : J.ι ≫ φ = (0 : J.toSheafOfModules ⟶ _) := by
    ext U s
    exact s.2
  let d := cokernel.desc J.ι φ hzero
  let F : RingedSpace.ModuleSheaf X.toRingedSpace :=
    ⟨(idealQuotient X.toRingedSpace J).val, (idealQuotient X.toRingedSpace J).isSheaf⟩
  let s := (cokernel.π J.ι).val.app (op ⊤) (1 : X.presheaf.obj (op ⊤))
  refine ⟨F.sectionGerm ⊤ (i z) trivial s, ?_⟩
  intro hs
  obtain ⟨V, hxV, a, ha⟩ := (F.sectionGerm_eq_zero_iff ⊤ (i z) trivial s).mp hs
  have hπ : (cokernel.π J.ι).val.app (op V) (1 : X.presheaf.obj (op V)) = 0 := by
    have hn := PresheafOfModules.naturality_apply (cokernel.π J.ι).val a.op (1 : Γ(X, ⊤))
    change (cokernel.π J.ι).val.app (op V) (X.presheaf.map a.op 1) = _ at hn
    rw [map_one] at hn
    exact hn.trans ha
  have hφ : φ.val.app (op V) (1 : X.presheaf.obj (op V)) = 0 := by
    have hd := congrArg (fun k => (SheafOfModules.Hom.val k).app (op V)
      (1 : X.presheaf.obj (op V))) (cokernel.π_desc J.ι φ hzero)
    change d.val.app (op V) ((cokernel.π J.ι).val.app (op V) (1 : Γ(X, V))) = _ at hd
    rw [hπ, map_zero] at hd
    exact hd.symm
  have hz : (1 : Z.presheaf.obj (op (i ⁻¹ᵁ V))) = 0 := by
    change i.app V 1 = 0 at hφ
    simpa using hφ
  simpa using congrArg (Z.presheaf.germ (i ⁻¹ᵁ V) z hxV) hz

end AlgebraicGeometry

end
