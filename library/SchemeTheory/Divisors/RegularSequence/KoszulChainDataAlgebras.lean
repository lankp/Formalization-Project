/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulChainDataAlgebras.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.KoszulSectionwiseDifferential
public import Preliminaries.ModulesOnSites.Sheaf.KoszulSheafDifferential
public import Preliminaries.ModulesOnSites.Sheaf.KoszulSheafifiedDifferential
public import SchemeTheory.Divisors.RegularSequence.StalkTests

/-!
# The Koszul complex of a sequence of sections

Let `φ : O ^ r ⟶ O` be a morphism from a finite free sheaf to a sheaf of rings on a space. The
Koszul differential on the exterior powers of `O ^ r` is the sheafification of the differential on
sections. It satisfies the Leibniz rule and is `φ` in degree one, so it gives the Koszul complex of
`φ`.

## Main definitions

* `DCAG.RegularSequence.koszulDual`: the morphism `φ` on sections.
* `DCAG.RegularSequence.koszulD`: the Koszul differential.
* `DCAG.RegularSequence.koszulChainData`: the Koszul complex.

## Main results

* `DCAG.RegularSequence.koszulD_exteriorGenerator`: the differential in degree one.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 063C](https://stacks.math.columbia.edu/tag/063C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open PresheafOfModules

universe u

namespace DCAG.RegularSequence

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}} {r : ℕ}

/-! ### The differential -/

/-- The presheaf of modules underlying `O ^ r`. -/
noncomputable abbrev koszulValPresheaf (Osharp : Sheaf (Opens.grothendieckTopology ↥X)
    CommRingCat.{u}) (r : ℕ) :
    PresheafOfModules.{u} (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) :=
  SheafOfModules.valPresheaf (Opens.grothendieckTopology ↥X) (koszulFreeSheaf Osharp r)

/-- The identity of `O`, as a morphism of presheaves of rings, along which the exterior powers are
sheafified. -/
noncomputable abbrev koszulAlpha :
    (Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) ⟶
      (toRingCat (Opens.grothendieckTopology ↥X) Osharp).obj :=
  toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj)

/-- The graded algebra of the exterior powers of the sections of `O ^ r`. -/
noncomputable abbrev koszulPreAlgebra :
    DCAG.GradedAlgebra (PresheafOfModules.SectionwiseDual.extPowFamily
      (koszulValPresheaf Osharp r)) :=
  (PresheafOfModules.extPowGradedAlgebra (koszulValPresheaf Osharp r)).extend

/-- The morphism `φ` on the sections over `U`, as a linear form. -/
noncomputable def koszulDualApp
    (φ : koszulFreeSheaf Osharp r ⟶
      SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))
    (U : (Opens ↥X)ᵒᵖ) :
    Module.Dual ((Osharp.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj U)
      ((koszulValPresheaf Osharp r).obj U) :=
  ConcreteCategory.hom (φ.val.app U)

/-- The morphism `φ` on sections, as a compatible family of linear forms. -/
noncomputable def koszulDual
    (φ : koszulFreeSheaf Osharp r ⟶
      SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)) :
    PresheafOfModules.SectionwiseDual.{u, u, u, u} (koszulValPresheaf Osharp r) where
  app U := koszulDualApp φ U
  naturality f m := (PresheafOfModules.naturality_apply φ.val f m).symm

variable (φ : koszulFreeSheaf Osharp r ⟶
  SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp))

/-- The Koszul differential of `φ` on the exterior powers of `O ^ r`: the sheafification of the
differential on sections. -/
noncomputable def koszulD (n : ℤ) :
    (koszulAlgebras Osharp r).exterior.piece n ⟶
      (koszulAlgebras Osharp r).exterior.piece (n - 1) :=
  (koszulPreAlgebra (Osharp := Osharp) (r := r)).sheafifyD
    (koszulAlpha (Osharp := Osharp)) (koszulDual φ).extKoszulD n

/-! ### The differential in degree one -/

/-- The isomorphism `O ≅ ⋀⁰` maps `y` to `y • 1`. -/
private theorem smul_one_eq (V : (Opens ↥X)ᵒᵖ)
    (y : (toRingCat (Opens.grothendieckTopology ↥X) Osharp).obj.obj V) :
    y • (koszulAlgebras Osharp r).exterior.one.eval V =
      (koszulAlgebras Osharp r).exteriorPieceZeroIsoUnit.inv.val.app V y :=
  (koszulAlgebras Osharp r).exteriorPieceZeroIsoUnit_smul_one V _ _
    (iso_hom_val_app_inv_val_app (koszulAlgebras Osharp r).exteriorPieceZeroIsoUnit V y)

/-- The isomorphism of the sheafification of `O ^ r` with `O ^ r` maps the image of a section to the
section. -/
private theorem sheafifyValIso_unit (V : (Opens ↥X)ᵒᵖ) (m : (koszulValPresheaf Osharp r).obj V) :
    (SheafOfModules.sheafifyValIso (Opens.grothendieckTopology ↥X)
        (koszulFreeSheaf Osharp r)).hom.val.app V
      (Hom.app (sheafifyUnit (koszulAlpha (Osharp := Osharp))
        (koszulValPresheaf Osharp r)) V m) = m :=
  congrArg (fun k ↦ Hom.app k V m)
    ((PresheafOfModules.sheafificationAdjunction
      (koszulAlpha (Osharp := Osharp))).right_triangle_components (koszulFreeSheaf Osharp r))

/-- The differential in degree one on the image of a section of `O ^ r`. -/
private theorem koszulD_generator_unit (V : (Opens ↥X)ᵒᵖ)
    (m : (koszulValPresheaf Osharp r).obj V) :
    (((SheafOfModules.sheafifyValIso (Opens.grothendieckTopology ↥X)
            (koszulFreeSheaf Osharp r)).hom ≫
          (koszulAlgebras Osharp r).exteriorGenerator) ≫ koszulD φ 1).val.app V
        (Hom.app (sheafifyUnit (koszulAlpha (Osharp := Osharp))
          (koszulValPresheaf Osharp r)) V m) =
      (koszulDual φ).app V m • (koszulAlgebras Osharp r).exterior.one.eval V := by
  have hgen : ((SheafOfModules.sheafifyValIso (Opens.grothendieckTopology ↥X)
          (koszulFreeSheaf Osharp r)).hom ≫
        (koszulAlgebras Osharp r).exteriorGenerator) =
      SheafOfModules.sectionwiseExteriorAlgebraGen (Opens.grothendieckTopology ↥X)
        (𝟙 Osharp.obj) (koszulValPresheaf Osharp r) :=
    Iso.hom_inv_id_assoc _ _
  have e1 := DCAG.GradedAlgebra.sheafifyGen_unit (koszulAlpha (Osharp := Osharp))
    (koszulPreAlgebra (Osharp := Osharp) (r := r))
    (PresheafOfModules.extPowGen (koszulValPresheaf Osharp r)) V m
  rw [hgen]
  exact ((congrArg (fun z ↦ (koszulD φ 1).val.app V z) e1).trans
      ((DCAG.GradedAlgebra.sheafifyD_unit (koszulAlpha (Osharp := Osharp))
          (koszulPreAlgebra (Osharp := Osharp) (r := r)) (koszulDual φ).extKoszulD 1 V
          (Hom.app (PresheafOfModules.extPowGen (koszulValPresheaf Osharp r)) V m)).trans
        ((congrArg (fun z ↦ Hom.app (sheafifyUnit (koszulAlpha (Osharp := Osharp))
              (PresheafOfModules.SectionwiseDual.extPowFamily
                (koszulValPresheaf Osharp r) (1 - 1))) V z)
            ((koszulDual φ).extKoszulD_extPowGen V m)).trans
          (map_smul _ _ _))))

/-- The Koszul differential maps a section `e` of `O ^ r ≅ ⋀¹` to `φ e • 1`. -/
theorem koszulD_exteriorGenerator (U : (Opens ↥X)ᵒᵖ)
    (e : (koszulFreeSheaf Osharp r).val.obj U) :
    (koszulD φ 1).val.app U ((koszulAlgebras Osharp r).exteriorGenerator.val.app U e) =
      unitScalar φ U e • (koszulAlgebras Osharp r).exterior.one.eval U := by
  have hmor :
      (SheafOfModules.sheafifyValIso (Opens.grothendieckTopology ↥X)
          (koszulFreeSheaf Osharp r)).hom ≫
        ((koszulAlgebras Osharp r).exteriorGenerator ≫ koszulD φ 1) =
      (SheafOfModules.sheafifyValIso (Opens.grothendieckTopology ↥X)
          (koszulFreeSheaf Osharp r)).hom ≫
        (φ ≫ (koszulAlgebras Osharp r).exteriorPieceZeroIsoUnit.inv) := by
    rw [← Category.assoc, ← Category.assoc]
    refine PresheafOfModules.sheafification_hom_ext_apply
      (koszulAlpha (Osharp := Osharp)) ?_
    intro V m
    refine ((koszulD_generator_unit φ V m).trans
      (smul_one_eq V (ConcreteCategory.hom (φ.val.app V) m))).trans ?_
    exact (congrArg (fun y ↦
      (koszulAlgebras Osharp r).exteriorPieceZeroIsoUnit.inv.val.app V (φ.val.app V y))
        (sheafifyValIso_unit V m)).symm
  have hc := SheafOfModules.hom_congr_app_apply ((cancel_epi _).1 hmor) U e
  exact hc.trans (smul_one_eq U _).symm

/-- The statement of `koszulD_exteriorGenerator` in terms of the quotient map from the tensor
algebra. -/
theorem koszulD_generator (U : (Opens ↥X)ᵒᵖ) (e : (koszulFreeSheaf Osharp r).val.obj U) :
    (koszulD φ 1).val.app U ((koszulAlgebras Osharp r).exteriorGenerator.val.app U e) =
      ((koszulAlgebras Osharp r).tensorToExterior.app 0).val.app U
        (((koszulAlgebras Osharp r).tensorPieceIso 0).inv.val.app U (φ.val.app U e)) := by
  refine (koszulD_exteriorGenerator φ U e).trans ?_
  have hc : (koszulAlgebras Osharp r).tensorPieceZeroIsoUnit.hom.val.app U
      (((koszulAlgebras Osharp r).tensorPieceIso 0).inv.val.app U (φ.val.app U e)) =
      unitScalar φ U e :=
    iso_hom_val_app_inv_val_app ((koszulAlgebras Osharp r).tensorPieceIso 0) U (φ.val.app U e)
  rw [← (koszulAlgebras Osharp r).tensorPieceZeroIsoUnit_smul_one U _ _ hc, map_smul,
    (koszulAlgebras Osharp r).tensorToExterior.map_one U]

/-! ### The complex -/

/-- The Koszul complex of `φ : O ^ r ⟶ O` with its differential, the Leibniz rule and the value in
degree one. -/
noncomputable def koszulChainData : KoszulChainData.{u, u, u} (koszulAlgebras Osharp r) φ where
  d n := koszulD φ n
  d_mul n m U a b :=
    (koszulPreAlgebra (Osharp := Osharp) (r := r)).sheafifyD_mul
      (koszulAlpha (Osharp := Osharp)) (koszulDual φ).extKoszulD
      (fun n m Y x y ↦ (koszulDual φ).extKoszulD_mul n m Y x y) n m U a b
  d_generator U e := koszulD_generator φ U e
  chain := (koszulPreAlgebra (Osharp := Osharp) (r := r)).sheafifyChain
    (koszulAlpha (Osharp := Osharp)) (koszulDual φ).extKoszulD
    fun n ↦ (koszulDual φ).extKoszulD_comp n
  chain_X _ := rfl
  chain_d n := (koszulPreAlgebra (Osharp := Osharp) (r := r)).sheafifyChain_d
    (koszulAlpha (Osharp := Osharp)) (koszulDual φ).extKoszulD _ n

end DCAG.RegularSequence

end
