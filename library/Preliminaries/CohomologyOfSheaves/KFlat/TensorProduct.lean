/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Homology.BifunctorAssociator
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Localization.Trifunctor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# The tensor product of complexes with a K-flat complex is K-flat

Let `R` be a sheaf of commutative rings on a site. If `K` and `L` are K-flat complexes of
`R`-modules then the total tensor product `Tot(K ⊗_R L)` is K-flat.

The proof transports the associativity of the objectwise tensor product of presheaves of
modules through sheafification, using the localization-theoretic associator, and then applies
the mapping-bifunctor associator for complexes.

## Main results

* `DCAG.SheafOfModules.kFlat_tensorComplex`: K-flatness of the total tensor product.

## Implementation notes

Every object here is spelled over `(DCAG.SheafOfModules.Tensor.ringSheaf R).obj`, the structure
presheaf used by `PresheafOfModules.sheafification` and `SheafOfModules.forget`, rather than over
`AlgebraicGeometry.SheafOfModules.ringPresheaf R.obj`. The two are definitionally but not
reducibly equal, so a rewrite whose pattern mixes them does not fire; the boundary is crossed
only in term position, where a single definitional check settles it. Sheafification, its
adjunction and unit, and the canonical `PresheafOfModules.tensorBifunctor` and `Tensor.sheafTensor`
bifunctors are used directly, without file-local spelling wrappers. Mathlib's sheafification is
the localization functor throughout; `Tensor.sheafTensor` ends with the sealed
`Tensor.sheafification`, and the comparison `sheafTensorSheafifyIso` crosses to it through
`Tensor.sheafificationIso`.

## References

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
    (fun module => DCAG.SheafOfModules.TensorRaised.presheafTensorSwapIso.{u, v, w, w}
      (O := R.obj) F module)
    (fun morphism =>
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
    ((congrArg₂ (fun a b => PresheafOfModules.tensorHom a b) hfg huv).trans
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

/-- Sheafifying the objectwise tensor product of two presheaves gives the tensor product of
their sheafifications: Mathlib's sheafification applied to the tensor of the two units, followed
by the identification `Tensor.sheafificationIso` with the sealed sheafification that ends
`Tensor.sheafTensor`. -/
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
  NatIso.ofComponents (fun Q => sheafTensorSheafifyIso R P Q) (by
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
  iso := (NatIso.ofComponents (fun P => sheafTensorSheafifyNatIso R P) fun f =>
    NatTrans.ext (funext fun Q => (sheafTensorSheafifyIso_naturality_left R f Q).symm)).symm

/-! ### The associator -/

/-- Associativity of the objectwise tensor product, as an isomorphism of trifunctors. This is
the monoidal associator of `PresheafOfModules`, curried; the monoidal structure is the one
`Tag 05NB`'s module provides at this file's spelling of the structure presheaf. -/
noncomputable def presheafTensorAssocNatIso :
    CategoryTheory.bifunctorComp₁₂
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj) ≅
      CategoryTheory.bifunctorComp₂₃
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj)
        (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} R.obj) :=
  CategoryTheory.MonoidalCategory.curriedAssociatorNatIso
    (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)

/-- The associator for the tensor product of sheaves of modules, obtained by transporting the
objectwise associator through sheafification. -/
noncomputable def sheafTensorAssociatorAux :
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

/-- **The associator for the tensor product of sheaves of modules**, at Tag 06YM's spelling. -/
noncomputable def sheafTensorAssociator :
    CategoryTheory.bifunctorComp₁₂ (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) ≅
      CategoryTheory.bifunctorComp₂₃ (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) :=
  sheafTensorAssociatorAux R

/-! ### Colimit preservation in each variable -/

/-- Tensoring on the left and tensoring on the right agree, after sheafification. -/
noncomputable def sheafTensorMod_flipIso
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor (J := J) (R)).obj P ≅
      (Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj P :=
  NatIso.ofComponents
    (fun Q => (Tensor.sheafification R).mapIso
      ((tensorCommIso R ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj
        P)).app
        ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj Q)))
    (by
      intro Q Q' f
      have h := congrArg
        (fun k => (Tensor.sheafification R).map k)
        ((tensorCommIso R
          ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).obj P)).hom.naturality
          ((SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf R)).map f))
      exact
        ((Tensor.sheafification R).map_comp _ _).symm.trans
        (h.trans ((Tensor.sheafification R).map_comp _ _)))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **Tag 05NB.** Tensoring with a fixed sheaf of modules on the left preserves colimits. -/
@[ega "0 4.1.5" "partial, tensor product"]
theorem sheafTensorMod_obj_preservesColimits
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{0, w} ((Tensor.sheafTensor.{u, v, w, w, w} R).obj P) :=
  -- The sheaf-condition composition omitted from this statement is supplied here from the
  -- unconditional fact: `forget₂ CommRingCat RingCat` preserves limits of every size.
  have := DCAG.hasSheafCompose_forget₂_commRingCat.{w, v, u} J
  DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits J R P

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **Tag 05NB.** Tensoring with a fixed sheaf of modules on the right preserves colimits. -/
@[ega "0 4.1.5" "partial, tensor product"]
theorem sheafTensorMod_flip_obj_preservesColimits
    (P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{0, w} ((Tensor.sheafTensor.{u, v, w, w, w} R).flip.obj P) := by
  have := sheafTensorMod_obj_preservesColimits R P
  exact preservesColimits_of_natIso (sheafTensorMod_flipIso R P)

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

/-- **Stacks 079R.** The total tensor product of two K-flat complexes of sheaves of modules is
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
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) := fun i j => by infer_instance
  let _ : HomologicalComplex.HasGoodTrifunctor₂₃Obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) F K L
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) := fun i j => by infer_instance
  let e := HomologicalComplex.mapBifunctorAssociator (sheafTensorAssociator R)
    F K L (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  exact ((hL _ (hK F hF)) i).of_iso e

end DCAG.SheafOfModules
