/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricSituation/Quasicoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SymmetricSituation.SliceRestriction

/-!
# The symmetric algebra in degree one

## Main definitions

* `PresheafOfModules.symmetricAlgebraGenIso`: the symmetric algebra of a presheaf of modules `F` in
  degree one is `F`.
* `SheafOfModules.sheafifiedSymmetricPieceOneIso`: the symmetric algebra of a sheaf of modules `F`
  in degree one is `F`.

## Main results

* `SymmetricAlgebra.ι_injective`: the homomorphism `M → Sym_R(M)` is injective.
* `PresheafOfModules.symmetricAlgebraGen_injective`: on sections, the morphism `F ⟶ Sym(F)` is
  injective.
* `PresheafOfModules.symmetricAlgebraGen_surjective`: on sections, the morphism of `F` into the
  symmetric algebra in degree one is surjective.
* `DCAG.SliceAlgebra.isQuasicoherent_piece_of_symmetricPowerPresentations`: the homogeneous parts of
  the symmetric algebra are quasi-coherent if they have presentations locally.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite PresheafOfModules
  TrivSqZeroExt

universe v u w a

/-- The homomorphism `M → Sym_R(M)` is injective. -/
theorem SymmetricAlgebra.ι_injective (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Function.Injective (SymmetricAlgebra.ι R M) := by
  let _ : Module Rᵐᵒᵖ M :=
    Module.compHom M ((RingHom.id R).fromOpposite fun a b ↦ mul_comm a b)
  have _ : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  let _ : CommRing (TrivSqZeroExt R M) := TrivSqZeroExt.commRing
  let f : M →ₗ[R] TrivSqZeroExt R M :=
    { toFun := fun m ↦ inr m
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp }
  intro a b hab
  have h : ∀ m : M, (SymmetricAlgebra.lift f) (SymmetricAlgebra.ι R M m) = inr m := fun m ↦ by
    simp [f]
  have h2 := h a
  rw [hab, h b] at h2
  exact inr_injective h2.symm

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat))

/-- On sections, the morphism `F ⟶ Sym(F)` is injective. -/
theorem symmetricAlgebraGen_injective (X : Cᵒᵖ) :
    Function.Injective (PresheafOfModules.Hom.app (symPowIntGen F) X) := fun _ _ h ↦
  SymmetricAlgebra.ι_injective _ _ (congrArg Subtype.val h)

/-- On sections, the morphism of `F` into the symmetric algebra in degree one is surjective. -/
theorem symmetricAlgebraGen_surjective (X : Cᵒᵖ) :
    Function.Surjective (PresheafOfModules.Hom.app (symPowIntGen F) X) := by
  rintro ⟨x, hx⟩
  replace hx : x ∈ SymPow.symmetricPower 1 ((O ⋙ forget₂ _ RingCat).obj X) (F.obj X) := hx
  rw [SymPow.symmetricPower, pow_one] at hx
  obtain ⟨m, rfl⟩ := hx
  exact ⟨m, Subtype.ext rfl⟩

/-- The symmetric algebra of a presheaf of modules `F` in degree one is `F`. -/
noncomputable def symmetricAlgebraGenIso : F ≅ symPowInt 1 F := by
  have hiso : ∀ X : Cᵒᵖ, IsIso ((symPowIntGen F).app X) := fun X ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨symmetricAlgebraGen_injective F X, symmetricAlgebraGen_surjective F X⟩
  refine isoMk (fun X ↦ asIso ((symPowIntGen F).app X)) ?_
  intro X Y f
  exact (symPowIntGen F).naturality f

/-- The morphism of `symmetricAlgebraGenIso` is the inclusion of the generators. -/
@[simp]
theorem symmetricAlgebraGenIso_hom :
    (symmetricAlgebraGenIso F).hom = symPowIntGen F := rfl

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- The symmetric algebra of a sheaf of modules `F` in degree one is `F`. -/
noncomputable def sheafifiedSymmetricPieceOneIso :
    (sheafifiedSymmetricAlgebra J F).piece 1 ≅ F :=
  (PresheafOfModules.sheafification (𝟙 (toRingCat J Osharp).obj)).mapIso
      (PresheafOfModules.symmetricAlgebraGenIso F.val).symm ≪≫
    sheafifiedValIso J F

end SheafOfModules

namespace DCAG

open _root_.AlgebraicGeometry TopologicalSpace _root_.SheafOfModules

/-- The homogeneous parts of the symmetric algebra are quasi-coherent if they have presentations
locally. -/
theorem SliceAlgebra.isQuasicoherent_piece_of_symmetricPowerPresentations (X : Scheme.{u})
    (F : X.Modules) [F.IsQuasicoherent] (n : ℤ)
    (hpres : ∀ (Y : Opens ↥X)
      (G : SheafOfModules.{u} (toRingCat ((Opens.grothendieckTopology ↥X).over Y)
        (X.sheaf.over Y))), G.Presentation →
        ((sheafifiedSymmetricAlgebra ((Opens.grothendieckTopology ↥X).over Y) G).piece
          n).Presentation) :
    ((sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) F).piece n).IsQuasicoherent := by
  obtain ⟨q⟩ := (inferInstance : F.IsQuasicoherent).nonempty_quasicoherentData
  exact SliceAlgebra.isQuasicoherent_piece_of_presentations _ F q.coversTop n
    fun i ↦ hpres (q.X i) _ (q.presentation i)

end DCAG

end
