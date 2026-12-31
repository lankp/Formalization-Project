/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/BigEtaleStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global functions on an algebraic space as morphisms to the affine line

The global functions on an algebraic space `U` over a scheme `S` are the morphisms over `S` from `U`
to the affine line over `S`, naturally in `U`.

## Main definitions

* `CategoryTheory.Presheaf.costructuredArrowSectionsEquiv`: the compatible families of sections of a
  presheaf `G` over the representable presheaves over `F` are the morphisms `F ⟶ G`.
* `AlgebraicGeometry.Space.affineLineSpace`: the affine line over `S` as an algebraic space.
* `AlgebraicGeometry.Space.gammaAffineLineIso`: the affine line represents the presheaf of functions
  on the big fppf site over `S`.
* `AlgebraicGeometry.Space.globalFunctionsHomEquiv`: the global functions on an algebraic space are
  its morphisms to the affine line.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0DF9, 041F, 04P2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Presheaf

section

universe v' w'

variable {C : Type w'} [Category.{v'} C]

/-- The compatible families of sections of `G` over the representable presheaves over `F` are the
morphisms `F ⟶ G`. -/
@[sga "3 I 1.7.0"]
noncomputable def costructuredArrowSectionsEquiv (F G : Cᵒᵖ ⥤ Type v') :
    ((CostructuredArrow.proj yoneda F).op ⋙ G).sections ≃ (F ⟶ G) where
  toFun s := (isColimitTautologicalCocone F).desc
    { pt := G
      ι :=
        { app j := yonedaEquiv.symm (s.val (op j))
          naturality j k f := yonedaEquiv.injective <| by
            simp only [Functor.comp_map, CostructuredArrow.proj_map, Functor.const_obj_map,
              ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
            simpa using s.property f.op } }
  invFun η := by
    refine ⟨fun j ↦ yonedaEquiv (X := j.unop.left) (F := G) (j.unop.hom ≫ η), fun {j k} f ↦ ?_⟩
    change G.map f.unop.left.op (yonedaEquiv (j.unop.hom ≫ η)) = yonedaEquiv (k.unop.hom ≫ η)
    rw [yonedaEquiv_naturality, ← Category.assoc, CostructuredArrow.w f.unop]
  left_inv s := Subtype.ext <| funext fun j ↦
    (congrArg yonedaEquiv ((isColimitTautologicalCocone F).fac _ j.unop)).trans
      (yonedaEquiv.apply_symm_apply _)
  right_inv η := (isColimitTautologicalCocone F).hom_ext fun j ↦ by
    rw [(isColimitTautologicalCocone F).fac]
    exact yonedaEquiv.symm_apply_apply _

/-- The morphism of a compatible family of sections restricts to the section over each representable
presheaf. -/
theorem costructuredArrowSectionsEquiv_fac (F G : Cᵒᵖ ⥤ Type v')
    (s : ((CostructuredArrow.proj yoneda F).op ⋙ G).sections)
    (j : CostructuredArrow yoneda F) :
    j.hom ≫ costructuredArrowSectionsEquiv F G s =
      (yonedaEquiv (X := j.left) (F := G)).symm (s.val (op j)) :=
  (Presheaf.isColimitTautologicalCocone F).fac _ j

/-- The morphism of the restriction of a compatible family along `f : F' ⟶ F` is the composite with
`f`. -/
theorem costructuredArrowSectionsEquiv_natural
    {F F' G : Cᵒᵖ ⥤ Type v'} (f : F' ⟶ F)
    (s : ((CostructuredArrow.proj yoneda F).op ⋙ G).sections) :
    costructuredArrowSectionsEquiv F' G
      ⟨fun j ↦ s.val ((CostructuredArrow.map f).op.obj j),
        fun _ ↦ s.property ((CostructuredArrow.map f).op.map _)⟩ =
      f ≫ costructuredArrowSectionsEquiv F G s := by
  refine (isColimitTautologicalCocone F').hom_ext fun j ↦ ?_
  refine (costructuredArrowSectionsEquiv_fac F' G _ j).trans ?_
  exact (costructuredArrowSectionsEquiv_fac F G s ((CostructuredArrow.map f).obj j)).symm.trans
    (Category.assoc _ _ _)

end

end CategoryTheory.Presheaf

namespace AlgebraicGeometry.Space

/-! ### The affine line over `S` -/

/-- The global functions on a scheme over `S` are its morphisms over `S` to the affine line; the
coordinate has an arbitrary index type with one element. -/
@[sga "3 IV 3.3.3.2"]
noncomputable def affineLinePoints (S : Scheme.{u}) (Y : Over S)
    (n : Type u) [Unique n] : Γ(Y.left, ⊤) ≃ (Y ⟶ Over.mk ((AffineSpace n S) ↘ S)) :=
  letI := OverClass.fromOver Y
  (Equiv.funUnique n _).symm.trans <| (AffineSpace.homOverEquiv S).symm.trans
    { toFun f := Over.homMk f.1 ((Scheme.Hom.isOver_iff (S := S)).mp f.2)
      invFun f := ⟨f.left, (Scheme.Hom.isOver_iff (S := S)).mpr f.w⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The morphism to the affine line of the pullback of a function is the composite. -/
theorem affineLinePoints_natural (S : Scheme.{u})
    {Y Z : Over S} (n : Type u) [Unique n] (f : Y ⟶ Z) (s : Γ(Z.left, ⊤)) :
    f ≫ affineLinePoints S Z n s = affineLinePoints S Y n (f.left.appTop s) := by
  ext
  change f.left ≫ AffineSpace.homOfVector (Z.left ↘ S) (uniqueElim s) =
    AffineSpace.homOfVector (Y.left ↘ S) (uniqueElim (f.left.appTop s))
  rw [AffineSpace.comp_homOfVector, show f.left ≫ (Z.left ↘ S) = Y.left ↘ S by simp]
  congr 1

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The affine line over `S`, as an object of the big fppf site over `S`. -/
noncomputable def affineLineBigFppfOver : BigFppfOver B S hS :=
  have hA : B.Contains (AffineSpace PUnit.{u + 1} S) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (AffineSpace PUnit.{u + 1} S ↘ S) hS
  Over.mk (ObjectProperty.homMk (AffineSpace PUnit.{u + 1} S ↘ S) : B.obj hA ⟶ B.obj hS)

/-- The affine line over `S`, as an algebraic space over `S`. -/
noncomputable abbrev affineLineSpace : AlgebraicSpaces B S hS :=
  AlgebraicGeometry.yonedaSpace B S hS (affineLineBigFppfOver B S hS)

/-- The functions on an object of the big fppf site over `S` are its morphisms to the affine line.
See also [SGA 3, IV 3.3.3.2]. -/
noncomputable def affineLineChartPoints (Y : BigFppfOver B S hS) :
    Γ((BigFppfOver.toScheme B S hS).obj Y, ⊤) ≃ (Y ⟶ affineLineBigFppfOver B S hS) :=
  (affineLinePoints S ((Over.post B.inclusion).obj Y) PUnit.{u + 1}).trans
    ((Functor.FullyFaithful.ofFullyFaithful (Over.post B.inclusion)).homEquiv
      (Y := affineLineBigFppfOver B S hS)).symm

/-- The morphism to the affine line of a function on an object of the site is that of the scheme
over `S`. -/
theorem map_affineLineChartPoints
    (Y : BigFppfOver B S hS)
    (s : Γ((BigFppfOver.toScheme B S hS).obj Y, ⊤)) :
    (Over.post B.inclusion).map (affineLineChartPoints B S hS Y s) =
      affineLinePoints S ((Over.post B.inclusion).obj Y) PUnit.{u + 1} s :=
  (Functor.FullyFaithful.ofFullyFaithful (Over.post B.inclusion)).map_preimage _

/-- The morphism to the affine line of the pullback of a function on an object of the site is the
composite. -/
theorem affineLineChartPoints_natural
    {Y Z : BigFppfOver B S hS} (f : Y ⟶ Z)
    (s : Γ((BigFppfOver.toScheme B S hS).obj Z, ⊤)) :
    affineLineChartPoints B S hS Y
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map f).op).hom s) =
      f ≫ affineLineChartPoints B S hS Z s := by
  apply (Over.post B.inclusion).map_injective
  exact (map_affineLineChartPoints B S hS Y _).trans
    ((affineLinePoints_natural S PUnit.{u + 1} ((Over.post B.inclusion).map f) s).symm.trans
      ((congrArg (fun k ↦ (Over.post B.inclusion).map f ≫ k)
        (map_affineLineChartPoints B S hS Z s)).symm.trans
          ((Over.post B.inclusion).map_comp f _).symm))

/-- The affine line represents the presheaf of functions on the big fppf site over `S`.
See also [SGA 3, IV 3.3.3.2]. -/
@[sga "3 V 6.1" "(i)"]
noncomputable def gammaAffineLineIso :
    (BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ ⋙ forget CommRingCat ≅
      yoneda.obj (affineLineBigFppfOver B S hS) :=
  NatIso.ofComponents (fun Y ↦ (affineLineChartPoints B S hS Y.unop).toIso) fun f ↦ by
    ext s
    exact affineLineChartPoints_natural B S hS f.unop s

/-! ### Global functions as morphisms to the affine line -/

/-- The compatible families of functions on the schemes over a presheaf `F` are the morphisms from
`F` to the affine line. -/
noncomputable def chartFunctionsHomEquiv (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    chartFunctions B S hS F ≃ (F ⟶ (affineLineSpace B S hS).obj) :=
  (Presheaf.costructuredArrowSectionsEquiv F
    ((BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ ⋙ forget CommRingCat)).trans
      ((Iso.refl F).homCongr (gammaAffineLineIso B S hS))

/-- The morphism to the affine line of the pullback of a compatible family of functions is the
composite. -/
theorem chartFunctionsHomEquiv_natural
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : G ⟶ F)
    (s : chartFunctions B S hS F) :
    chartFunctionsHomEquiv B S hS G (chartFunctionsMap B S hS f s) =
      f ≫ chartFunctionsHomEquiv B S hS F s :=
  (congrArg (· ≫ (gammaAffineLineIso B S hS).hom)
    (Presheaf.costructuredArrowSectionsEquiv_natural
      (G := (BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ ⋙ forget CommRingCat) f s)).trans
    (Category.assoc _ _ _)

/-- The global functions on an algebraic space over `S` are its morphisms to the affine line. -/
noncomputable def globalFunctionsHomEquiv (U : AlgebraicSpaces B S hS) :
    globalFunctions' B S hS U.obj ≃ (U ⟶ affineLineSpace B S hS) :=
  ((globalFunctionsChartEquiv B S hS U).val.toEquiv.trans
    (chartFunctionsHomEquiv B S hS U.obj)).trans
    ((ObjectProperty.fullyFaithfulι _).homEquiv (X := U) (Y := affineLineSpace B S hS)).symm

/-- The morphism to the affine line of the pullback of a global function is the composite. -/
theorem globalFunctionsHomEquiv_natural
    {U V : AlgebraicSpaces B S hS} (f : V ⟶ U)
    (s : globalFunctions' B S hS U.obj) :
    globalFunctionsHomEquiv B S hS V (globalFunctionsMap B S hS f s) =
      f ≫ globalFunctionsHomEquiv B S hS U s := by
  refine ObjectProperty.hom_ext _ ?_
  exact (congrArg (chartFunctionsHomEquiv B S hS V.obj) (globalFunctionsMap_chart B S hS f s)).trans
    (chartFunctionsHomEquiv_natural B S hS f.hom _)

end AlgebraicGeometry.Space

end
