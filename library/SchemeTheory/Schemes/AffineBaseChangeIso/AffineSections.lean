/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.AffineBaseChangeIso.Transpose
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Global sections of a pullback along a map of affine schemes

Let `β : A ⟶ A'` be a homomorphism of rings and `N` a quasi-coherent module on `Spec A`.  The map
from `Γ(N, ⊤)` to the global sections of the pullback of `N` along `Spec β` exhibits these as `A'
⊗_A Γ(N, ⊤)`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.pullbackΓUnit`: this map
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.pullbackΓIso`: the isomorphism with `A' ⊗_A Γ(N, ⊤)`

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.pullbackΓIso_hom_one_tmul`: the isomorphism sends `1 ⊗
  m` to the image of `m` under `pullbackΓUnit`.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_transposeExtend_pullbackΓUnit`: the `A'`-linear
  map that `pullbackΓUnit` defines is an isomorphism.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct Opposite
open AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

variable {A A' : CommRingCat.{u}} (β : A ⟶ A')

/-- The `A`-linear map from the global sections of `N` to those of its pullback along `Spec β`. -/
def pullbackΓUnit (N : (Spec A).Modules) :
    moduleSpecΓFunctor.obj N ⟶ (ModuleCat.restrictScalars β.hom).obj
      (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map β)).obj N)) :=
  moduleSpecΓFunctor.map
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app N) ≫
    (pushforwardΓIso A A' β).hom.app _

/-- The global sections of the pullback of a quasi-coherent module `N` along `Spec β` are
`A' ⊗_A Γ(N, ⊤)`. -/
def pullbackΓIso (N : (Spec A).Modules) [N.IsQuasicoherent] :
    (ModuleCat.extendScalars β.hom).obj (moduleSpecΓFunctor.obj N) ≅
      moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (Spec.map β)).obj N) :=
  tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars β.hom).obj (moduleSpecΓFunctor.obj N)) ≪≫
    moduleSpecΓFunctor.mapIso
      ((pullbackTildeIso A A' β).app (moduleSpecΓFunctor.obj N)).symm ≪≫
    moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.pullback (Spec.map β)).mapIso
        (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ N)
          ((isQuasicoherent_iff_isIso_fromTildeΓ N).mp ‹_›)))

/-- The isomorphism `pullbackΓIso` sends `1 ⊗ m` to the image of `m` under `pullbackΓUnit`. -/
lemma pullbackΓIso_hom_one_tmul (N : (Spec A).Modules) [N.IsQuasicoherent]
    (m : moduleSpecΓFunctor.obj N) :
    (pullbackΓIso β N).hom ((1 : A') ⊗ₜ[A, β.hom] m) = (pullbackΓUnit β N).hom m := by
  have hcancel (x) :
      ((pullbackTildeIso A A' β).inv.app (moduleSpecΓFunctor.obj N)).val.app (.op ⊤)
        (((pullbackTildeIso A A' β).hom.app (moduleSpecΓFunctor.obj N)).val.app (.op ⊤) x) = x := by
    have h := (moduleSpecΓFunctor.mapIso
      ((pullbackTildeIso A A' β).app (moduleSpecΓFunctor.obj N))).hom_inv_id
    exact congr($(h).hom x)
  have hA : ((pullbackTildeIso A A' β).inv.app (moduleSpecΓFunctor.obj N)).val.app (.op ⊤)
      (tilde.toOpen ((ModuleCat.extendScalars β.hom).obj (moduleSpecΓFunctor.obj N)) ⊤
        ((1 : A') ⊗ₜ[A, β.hom] m))
      = ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app
          (tilde (moduleSpecΓFunctor.obj N))).val.app (.op ⊤)
          (tilde.toOpen (moduleSpecΓFunctor.obj N) ⊤ m) := by
    rw [← pullbackTildeIso_hom_app_unit_toOpen A A' β (moduleSpecΓFunctor.obj N) m]
    exact hcancel _
  have hlhs : (pullbackΓIso β N).hom ((1 : A') ⊗ₜ[A, β.hom] m) =
      ((Scheme.Modules.pullback (Spec.map β)).map (Scheme.Modules.fromTildeΓ N)).val.app (.op ⊤)
        (((pullbackTildeIso A A' β).inv.app (moduleSpecΓFunctor.obj N)).val.app (.op ⊤)
          (tilde.toOpen ((ModuleCat.extendScalars β.hom).obj (moduleSpecΓFunctor.obj N)) ⊤
            ((1 : A') ⊗ₜ[A, β.hom] m))) :=
    rfl
  have hnat := (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.naturality
    (Scheme.Modules.fromTildeΓ N)
  have hB := congr($(hnat).val.app (.op ⊤) (tilde.toOpen (moduleSpecΓFunctor.obj N) ⊤ m))
  have hC : (Scheme.Modules.fromTildeΓ N).val.app (.op ⊤)
      (tilde.toOpen (moduleSpecΓFunctor.obj N) ⊤ m) = m :=
    congr($(tilde.adjunction.right_triangle_components (Y := N)).hom m)
  rw [hlhs, hA]
  exact hB.symm.trans (congrArg
    (fun z ↦ ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app N).val.app
      (.op ⊤) z) hC)

/-- The `A'`-linear map from `A' ⊗_A Γ(N, ⊤)` that `pullbackΓUnit` defines is an isomorphism. -/
theorem isIso_transposeExtend_pullbackΓUnit (N : (Spec A).Modules) [N.IsQuasicoherent] :
    IsIso (transposeExtend β (pullbackΓUnit β N)) := by
  have h : transposeExtend β (pullbackΓUnit β N) = (pullbackΓIso β N).hom := by
    refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
    exact (transposeExtend_one_tmul β (pullbackΓUnit β N) m).trans
      (pullbackΓIso_hom_one_tmul β N m).symm
  rw [h]
  infer_instance

end DCAG.AlgebraicGeometry.AffineBaseChangeIso
