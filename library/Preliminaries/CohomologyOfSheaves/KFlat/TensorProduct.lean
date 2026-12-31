/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
import Preliminaries.Tags.StacksAttribute

/-!
# The tensor product of K-flat complexes is K-flat

Let `R` be a sheaf of commutative rings on a site. If `K` and `L` are K-flat complexes of
`R`-modules then `Tot(K ⊗_R L)` is K-flat ([Stacks, Tag 079R]), because the tensor product of
complexes is associative.

## Main definitions

* `DCAG.SheafOfModules.sheafTensorAssociator`: associativity of the tensor product of sheaves of
  modules, from that of the objectwise tensor product of presheaves by localization.

## Main results

* `DCAG.SheafOfModules.sheafTensor_obj_preservesSmallestColimits`,
  `DCAG.SheafOfModules.sheafTensor_flip_obj_preservesSmallestColimits`: the tensor product preserves
  colimits in each variable ([Stacks, Tag 05NB]).
* `DCAG.SheafOfModules.kFlat_tensorComplex`: K-flatness of the total tensor product.

## References

* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 079R](https://stacks.math.columbia.edu/tag/079R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.SheafOfModules

attribute [local implicit_reducible] PresheafOfModules.tensorBifunctor CategoryTheory.sheafCompose

/-! ### Sheafification and tensor bifunctors -/

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J CommRingCat.{w})
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-! ### Symmetry of the objectwise tensor product -/

section TensorComm

/-- Tensoring on the left and on the right agree by the canonical presheaf symmetry. -/
noncomputable def tensorCommIso
    (F : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj).obj F ≅
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj).flip.obj F :=
  NatIso.ofComponents
    (fun module ↦ DCAG.SheafOfModules.TensorRaised.presheafTensorSwapIso.{u, v, w, w}
      (O := R.obj) F module)
    (fun morphism ↦
      DCAG.SheafOfModules.TensorRaised.presheafTensorSwap_naturality.{u, v, w, w}
        (O := R.obj) (𝟙 F) morphism)

end TensorComm

/-! ### The two-variable tensor product of morphisms -/

/-- Two factorizations of a two-variable tensor product of composites agree when the factors do. -/
private theorem tensorHom_comp_eq_tensorHom_comp {D : Type*} [Category D]
    {O : Dᵒᵖ ⥤ CommRingCat.{w}}
    {P₁ P₂ P₃ P₂' Q₁ Q₂ Q₃ Q₂' : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat)}
    {f : P₁ ⟶ P₂} {g : P₂ ⟶ P₃} {f' : P₁ ⟶ P₂'} {g' : P₂' ⟶ P₃}
    {u : Q₁ ⟶ Q₂} {v : Q₂ ⟶ Q₃} {u' : Q₁ ⟶ Q₂'} {v' : Q₂' ⟶ Q₃}
    (hfg : f ≫ g = f' ≫ g') (huv : u ≫ v = u' ≫ v') :
    PresheafOfModules.tensorHom f u ≫ PresheafOfModules.tensorHom g v =
      PresheafOfModules.tensorHom f' u' ≫ PresheafOfModules.tensorHom g' v' :=
  (PresheafOfModules.tensorHom_comp f u g v).trans
    ((congrArg₂ (fun a b ↦ PresheafOfModules.tensorHom a b) hfg huv).trans
      (PresheafOfModules.tensorHom_comp f' u' g' v').symm)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Naturality of the two-variable tensor in its right argument. -/
lemma tensorHomMod_naturality_right
    {P Q Q' : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj}
    (ηP : P ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
      ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj P))
    (ηQ : Q ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
      ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj Q))
    (ηQ' : Q' ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
      ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj Q'))
    (g : Q ⟶ Q')
    (hη : ηQ ≫ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map
        ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map g) = g ≫ ηQ') :
    PresheafOfModules.tensorHom (O := R.obj) ηP ηQ ≫ PresheafOfModules.tensorHom (O := R.obj)
        (𝟙 ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj P)))
        ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map g)) =
      PresheafOfModules.tensorHom (O := R.obj) (𝟙 P) g ≫
        PresheafOfModules.tensorHom (O := R.obj) ηP ηQ' :=
  tensorHom_comp_eq_tensorHom_comp ((Category.comp_id ηP).trans (Category.id_comp ηP).symm) hη

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Naturality of the two-variable tensor in its left argument. -/
lemma tensorHomMod_naturality_left
    {P P' Q : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj}
    (ηP : P ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
      ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj P))
    (ηP' : P' ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
      ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj P'))
    (ηQ : Q ⟶ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
      ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj Q))
    (f : P ⟶ P')
    (hη : ηP ≫ (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map
        ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map f) = f ≫ ηP') :
    PresheafOfModules.tensorHom (O := R.obj) ηP ηQ ≫ PresheafOfModules.tensorHom (O := R.obj)
        ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map f))
        (𝟙 ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj Q))) =
      PresheafOfModules.tensorHom (O := R.obj) f (𝟙 Q) ≫
        PresheafOfModules.tensorHom (O := R.obj) ηP' ηQ :=
  tensorHom_comp_eq_tensorHom_comp hη ((Category.comp_id ηQ).trans (Category.id_comp ηQ).symm)

/-! ### Comparing the sheafified presheaf tensor product with the sheaf tensor product -/

/-- A square `a ≫ u' = u ≫ b` mapped by `L`, followed by a natural transformation `α : L ⟶ S`
on the target vertex, is the square mapped by `L` on `u` and by `S` on `b`. -/
private lemma map_comp_map_comp_app_eq_map_comp_app_comp_map {A B : Type*} [Category A]
    [Category B] {L S : A ⥤ B} (α : L ⟶ S) {X X' Y Y' : A} {a : X ⟶ X'} {u : X ⟶ Y}
    {u' : X' ⟶ Y'} {b : Y ⟶ Y'} (h : a ≫ u' = u ≫ b) :
    L.map a ≫ L.map u' ≫ α.app Y' = (L.map u ≫ α.app Y) ≫ S.map b := by
  rw [← L.map_comp_assoc, h, L.map_comp_assoc, α.naturality, Category.assoc]

/-- The sheafification of the objectwise tensor product of two presheaves is the tensor product of
their sheafifications. -/
noncomputable def sheafTensorSheafifyIso
    (P Q : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj
        (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj).obj P).obj Q) ≅
      ((Tensor.sheafTensor.{u, v, w, w, w} R).obj
        ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj P)).obj
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj Q) :=
  @asIso _ _ _ _
    ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map
      (PresheafOfModules.tensorHom (O := R.obj)
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app P)
        ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app Q)))
    (PresheafOfModules.isIso_sheafification_tensor_units.{v, u, w, w, w}
      (Osharp := R) J (𝟙 R.obj) P Q) ≪≫ (Tensor.sheafificationIso R).app _

/-- The comparison isomorphism, natural in the second variable. -/
noncomputable def sheafTensorSheafifyNatIso
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    (show PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⥤
        PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj from
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj).obj P) ⋙
        PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj) ≅
      PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj) ⋙
        (Tensor.sheafTensor.{u, v, w, w, w} R).obj
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj P) :=
  NatIso.ofComponents (fun Q ↦ sheafTensorSheafifyIso R P Q) (by
    intro Q Q' g
    have hbase := tensorHomMod_naturality_right R
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app P)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app Q)
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app Q') g
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (Tensor.ringSheaf R).obj)).unit.naturality g).symm)
    exact map_comp_map_comp_app_eq_map_comp_app_comp_map (Tensor.sheafificationIso R).hom
      hbase.symm)

/-! ### The localization lifting -/

/-- The comparison isomorphism is natural in the first variable too. -/
lemma sheafTensorSheafifyIso_naturality_left
    {P P' : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj}
    (f : P ⟶ P') (Q : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    (sheafTensorSheafifyIso R P Q).hom ≫
        ((Tensor.sheafTensor.{u, v, w, w, w} R).map
          ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map f)).app
            ((PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).obj Q) =
      (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).map
        (PresheafOfModules.tensorHom (O := R.obj) f (𝟙 Q)) ≫
          (sheafTensorSheafifyIso R P' Q).hom := by
  have hbase := tensorHomMod_naturality_left R
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app P)
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app P')
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (Tensor.ringSheaf R).obj)).unit.app Q) f
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (Tensor.ringSheaf R).obj)).unit.naturality f).symm)
  exact (map_comp_map_comp_app_eq_map_comp_app_comp_map (Tensor.sheafificationIso R).hom
    hbase.symm).symm

/-- The local isomorphisms of presheaves of modules. -/
abbrev sheafificationW :=
  J.W.inverseImage (PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)

/-- The sheaf tensor product is the localization of the objectwise tensor product. -/
@[instance_reducible]
noncomputable def sheafTensorLifting₂ :
    CategoryTheory.Localization.Lifting₂
      (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
      (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
      (sheafificationW R) (sheafificationW R)
      ((show PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⥤
            PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⥤
              PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj from
          PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)))
      (Tensor.sheafTensor.{u, v, w, w, w} R) where
  iso := (NatIso.ofComponents (fun P ↦ sheafTensorSheafifyNatIso R P) fun f ↦
    NatTrans.ext (funext fun Q ↦ (sheafTensorSheafifyIso_naturality_left R f Q).symm)).symm

/-! ### The associator -/

/-- Associativity of the objectwise tensor product, as an isomorphism of trifunctors. -/
noncomputable def presheafTensorAssocNatIso :
    CategoryTheory.bifunctorComp₁₂
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj) ≅
      CategoryTheory.bifunctorComp₂₃
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj) :=
  CategoryTheory.MonoidalCategory.curriedAssociatorNatIso
    (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)

/-- Associativity of the tensor product of sheaves of modules, from that of the objectwise tensor
product of presheaves. -/
noncomputable def sheafTensorAssociator :
    CategoryTheory.bifunctorComp₁₂
        (Tensor.sheafTensor.{u, v, w, w, w} R) (Tensor.sheafTensor.{u, v, w, w, w} R) ≅
      CategoryTheory.bifunctorComp₂₃
        (Tensor.sheafTensor.{u, v, w, w, w} R) (Tensor.sheafTensor.{u, v, w, w, w} R) := by
  letI : Presheaf.IsLocallyInjective J (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
    inferInstance
  letI : Presheaf.IsLocallySurjective J (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
    inferInstance
  letI : (PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj)).IsLocalization
      (sheafificationW R) := inferInstance
  letI := sheafTensorLifting₂ R
  exact CategoryTheory.Localization.associator
    (L₁ := PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
    (L₂ := PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
    (L₃ := PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
    (L₁₂ := PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
    (L₂₃ := PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
    (L := PresheafOfModules.sheafification (𝟙 (Tensor.ringSheaf R).obj))
    (W₁ := sheafificationW R) (W₂ := sheafificationW R) (W₃ := sheafificationW R)
    (W₁₂ := sheafificationW R) (W₂₃ := sheafificationW R)
    (F₁₂ := PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
    (G := PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
    (F := PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
    (G₂₃ := PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
    (iso := presheafTensorAssocNatIso R)
    (F₁₂' := Tensor.sheafTensor.{u, v, w, w, w} R) (G' := Tensor.sheafTensor.{u, v, w, w, w} R)
    (F' := Tensor.sheafTensor.{u, v, w, w, w} R) (G₂₃' := Tensor.sheafTensor.{u, v, w, w, w} R)

/-! ### Colimit preservation in each variable -/

/-- Tensoring on the left and tensoring on the right agree, after sheafification. -/
noncomputable def sheafTensorObjFlipIso
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor (J := J) (R)).obj P ≅
      (Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj P :=
  NatIso.ofComponents
    (fun Q ↦ (Tensor.sheafification R).mapIso
      ((tensorCommIso R ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
        P)).app
        ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj Q)))
    (by
      intro Q Q' f
      have h := congrArg
        (fun k ↦ (Tensor.sheafification R).map k)
        ((tensorCommIso R
          ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj P)).hom.naturality
          ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map f))
      exact
        ((Tensor.sheafification R).map_comp _ _).symm.trans
        (h.trans ((Tensor.sheafification R).map_comp _ _)))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Tensoring with a fixed sheaf of modules on the left preserves colimits. -/
@[ega "0 4.1.5" "partial, tensor product"]
theorem sheafTensorMod_obj_preservesColimits
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{0, w} ((Tensor.sheafTensor.{u, v, w, w, w} R).obj P) :=
  -- The sheaf-condition composition omitted from this statement is supplied here from the
  -- unconditional fact: `forget₂ CommRingCat RingCat` preserves limits of every size.
  have := DCAG.hasSheafCompose_forget₂_commRingCat.{w, v, u} J
  DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits J R P

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Tensoring with a fixed sheaf of modules on the right preserves colimits. -/
@[ega "0 4.1.5" "partial, tensor product"]
theorem sheafTensorMod_flip_obj_preservesColimits
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{0, w} ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj P) := by
  have := sheafTensorMod_obj_preservesColimits R P
  exact preservesColimits_of_natIso (sheafTensorObjFlipIso R P)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Tensoring on the left preserves colimits indexed in the smallest universe. -/
@[ega "0 4.1.5" "partial, tensor product"]
theorem sheafTensor_obj_preservesSmallestColimits
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{0, 0}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj P) := by
  have : PreservesColimitsOfSize.{0, w}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj P) :=
    sheafTensorMod_obj_preservesColimits R P
  exact preservesSmallestColimits_of_preservesColimits _

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Tensoring on the right preserves colimits indexed in the smallest universe. -/
theorem sheafTensor_flip_obj_preservesSmallestColimits
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{0, 0}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj P) := by
  have : PreservesColimitsOfSize.{0, w}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj P) :=
    sheafTensorMod_flip_obj_preservesColimits R P
  exact preservesSmallestColimits_of_preservesColimits _

/-! ### K-flatness of the total tensor product -/

variable [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) (ComplexShape.up ℤ)]

/-- The total tensor product of two K-flat complexes of sheaves of modules is
K-flat. -/
@[stacks 079R]
theorem kFlat_tensorComplex
    {K L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ}
    (hK : DCAG.SheafOfModules.IsKFlat R K) (hL : DCAG.SheafOfModules.IsKFlat R L) :
    DCAG.SheafOfModules.IsKFlat R (((DCAG.SheafOfModules.Tensor.tensorComplex R).obj K).obj L)
      := by
  intro F hF i
  let _ := sheafTensor_obj_preservesSmallestColimits R
  let _ := sheafTensor_flip_obj_preservesSmallestColimits R
  let _ : HomologicalComplex.HasGoodTrifunctor₁₂Obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) F K L
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) := fun i j ↦ by infer_instance
  let _ : HomologicalComplex.HasGoodTrifunctor₂₃Obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) F K L
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) := fun i j ↦ by infer_instance
  let e := HomologicalComplex.mapBifunctorAssociator (sheafTensorAssociator R)
    F K L (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  exact ((hL _ (hK F hF)) i).of_iso e

end DCAG.SheafOfModules
