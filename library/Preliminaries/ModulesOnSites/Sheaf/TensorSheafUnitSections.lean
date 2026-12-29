/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Sheaf.TensorUnitSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk

/-!
# The unitors of the tensor product sheaf, computed on sections

The tensor product `F ⊗_{𝒪_X} G` of two sheaves of `𝒪_X`-modules on a ringed space is the
sheafification of `U ↦ F(U) ⊗_{𝒪_X(U)} G(U)` (Tag 01CA), taken with the sealed
`DCAG.SheafOfModules.Tensor.sheafification`. Its right unitor, built as the sealed
sheafification of the presheaf-level unitor followed by the counit of the sheafification
adjunction, sends the local section `s ⊗ r` of `F ⊗_{𝒪_X} 𝒪_X` to `r • s`.

## Main results

* `DCAG.SheafOfModules.TensorUnit.exists_sieve_sum_toTensorSheafSection`: a section of
  `F ⊗_{𝒪_X} G` is, on a covering sieve, a finite sum of pure tensors, by local surjectivity of
  the unit of `DCAG.SheafOfModules.Tensor.sheafificationAdjunction`.

## Implementation notes

`tensorSheafUnitRightIso_hom_toTensorSheafSection` is stated at the explicit composite
`(DCAG.SheafOfModules.Tensor.sheafification _).mapIso (ρ_ F.val) ≪≫
DCAG.SheafOfModules.sheafificationCounitIso _ F`, which is the definition of
`AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso`; it is that declaration's section
formula read at the unfolded composite.

`AlgebraicGeometry.tensorSheafUnitLeft`, the left unitor obtained from the monoidal structure
localized along sheafification, is a different morphism `𝒪_X ⊗ F ⟶ F` and is not compared with
`AlgebraicGeometry.SheafOfModules.tensorSheafUnitLeftIso` here.

`SheafOfModules.unit` is not syntactically the monoidal unit on presheaves of modules but
coincides with it definitionally, so `λ_ F.val` and `ρ_ F.val` typecheck at the Tag 01CB types
with no transport.

For `Y : AlgebraicGeometry.Scheme` and `M : Y.Modules` the statements apply at
`Y.toRingedSpace`, but the scalar must be spelled `r : Y.ringCatSheaf.obj.obj U`: instance search
does not unfold `Scheme.ringCatSheaf` and so does not find the action on `M.val.obj U` of a scalar
of `(DCAG.SheafOfModules.TensorStalkRingedSpace.O Y.toRingedSpace).obj U`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

noncomputable section

namespace DCAG.SheafOfModules.TensorUnit

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
  (F : SheafOfModules.{u} (structureSheafRing X))

/-- A section of the tensor product sheaf is locally a finite sum of pure tensors: for every
section `t` of `F ⊗_{𝒪_X} G` over `U` there is a covering sieve of `U` on each of whose members
`t` restricts to `∑ j, a j ⊗ b j` for finitely many local sections `a j` of `F` and `b j` of
`G`. -/
public theorem exists_sieve_sum_toTensorSheafSection
    (G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier)
    (t : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      (F)).obj (G))).val.obj (Opposite.op U)) :
    ∃ S : Sieve U, S ∈ DCAG.SheafOfModules.TensorStalkRingedSpace.JX X U ∧
      ∀ ⦃V : TopologicalSpace.Opens X.carrier⦄ (k : V ⟶ U), S.arrows k →
        ∃ (n : ℕ) (a : Fin n → F.val.obj (Opposite.op V))
          (b : Fin n → G.val.obj (Opposite.op V)),
          ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
            (F)).obj (G))).val.map k.op t =
            ∑ j, DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G
            (Opposite.op V)
              (a j ⊗ₜ[X.presheaf.obj (Opposite.op V)] b j) := by
  refine ⟨_, (DCAG.SheafOfModules.Tensor.isLocallySurjective_sheafificationAdjunction_unit_app
      ⟨X.presheaf, X.IsSheaf⟩
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).imageSieve_mem t,
    fun V k ⟨z, hz⟩ => ?_⟩
  obtain ⟨n, a, b, hab⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨n, a, b, hz.symm.trans ?_⟩
  rw [hab]
  exact map_sum (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app (Opposite.op V)).hom _
    Finset.univ

end DCAG.SheafOfModules.TensorUnit

end

end
