/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/PiEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.Categories.Localization.DiscreteDiagrams

/-!
# The derived category of a product of abelian categories

Let `F i : A ⥤ B i` be a family of functors such that `A ⥤ ∏ i, B i` is an equivalence. The index
set is arbitrary.

## Main results

* `CategoryTheory.Functor.isEquivalence_pi'_mapHomotopyCategory`: if the `F i` are additive, then
  `K(A) ⥤ ∏ i, K(B i)` is an equivalence.
* `CategoryTheory.Functor.quasiIso_iff_forall_map`: if the `F i` are exact, a morphism of `K(A)` is
  a quasi-isomorphism if and only if its images in the `K(B i)` are.
* `CategoryTheory.Functor.isEquivalence_pi'_mapDerivedCategory`: if the `F i` are exact, then
  `D(A) ⥤ ∏ i, D(B i)` is an equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe w vA uA vB uB

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {ι : Type w} {B : ι → Type uB}
  [∀ i, Category.{vB} (B i)] (F : ∀ i, A ⥤ B i)

section Preimage

variable [(Functor.pi' F).IsEquivalence]

/-- The morphism `X ⟶ Y` of `A` with image `f i` under each `F i`. -/
def piPreimage {X Y : A} (f : ∀ i, (F i).obj X ⟶ (F i).obj Y) : X ⟶ Y :=
  (Functor.pi' F).preimage (show (Functor.pi' F).obj X ⟶ (Functor.pi' F).obj Y from f)

/-- The image of `piPreimage F f` under `F i` is `f i`. -/
@[simp]
theorem map_piPreimage {X Y : A} (f : ∀ i, (F i).obj X ⟶ (F i).obj Y) (i : ι) :
    (F i).map (piPreimage F f) = f i :=
  congrFun ((Functor.pi' F).map_preimage
    (show (Functor.pi' F).obj X ⟶ (Functor.pi' F).obj Y from f)) i

/-- Two morphisms of `A` are equal if their images under all `F i` are. -/
theorem pi_hom_ext {X Y : A} {f g : X ⟶ Y} (h : ∀ i, (F i).map f = (F i).map g) : f = g :=
  (Functor.pi' F).map_injective (funext h)

/-- The isomorphism of `Y i` with the image under `F i` of the object of `A` given by the family
`Y`. -/
def piObjIso (Y : ∀ i, B i) (i : ι) : (F i).obj ((Functor.pi' F).objPreimage Y) ≅ Y i :=
  Pi.isoApp ((Functor.pi' F).objObjPreimageIso Y) i

end Preimage

section Homotopy

variable [Preadditive A] [∀ i, Preadditive (B i)] [∀ i, (F i).Additive]
  {β : Type*} (c : ComplexShape β)

/-- The complex of `A` given by a family of complexes of the `B i`. -/
def piAssembleComplex [(Functor.pi' F).IsEquivalence]
    (C : ∀ i, HomologicalComplex (B i) c) : HomologicalComplex A c where
  X p := (Functor.pi' F).objPreimage fun i ↦ (C i).X p
  d p q := piPreimage F fun i ↦
    (piObjIso F (fun i ↦ (C i).X p) i).hom ≫ (C i).d p q ≫
      (piObjIso F (fun i ↦ (C i).X q) i).inv
  shape p q h := pi_hom_ext F fun i ↦ by simp [(C i).shape p q h]
  d_comp_d' p q r _ _ := pi_hom_ext F fun i ↦ by simp

/-- The isomorphism of `(C i)ᵖ` with the image under `F i` of the term in degree `p` of the complex
given by the family `C`. -/
def piAssembleComplexXIso [(Functor.pi' F).IsEquivalence]
    (C : ∀ i, HomologicalComplex (B i) c) (i : ι) (p : β) :
    (F i).obj ((piAssembleComplex F c C).X p) ≅ (C i).X p :=
  piObjIso F (fun i ↦ (C i).X p) i

/-- The image under `F i` of the differential of the complex given by the family `C` is that of `C
i`, up to `piAssembleComplexXIso`. -/
theorem map_piAssembleComplex_d [(Functor.pi' F).IsEquivalence]
    (C : ∀ i, HomologicalComplex (B i) c) (i : ι) (p q : β) :
    (F i).map ((piAssembleComplex F c C).d p q) =
      (piAssembleComplexXIso F c C i p).hom ≫ (C i).d p q ≫
        (piAssembleComplexXIso F c C i q).inv :=
  map_piPreimage F _ i

/-- The isomorphisms `piAssembleComplexXIso` commute with the differentials. -/
theorem piAssembleComplexXIso_comp_d [(Functor.pi' F).IsEquivalence]
    (C : ∀ i, HomologicalComplex (B i) c) (i : ι) (p q : β) :
    (piAssembleComplexXIso F c C i p).hom ≫ (C i).d p q =
      (F i).map ((piAssembleComplex F c C).d p q) ≫ (piAssembleComplexXIso F c C i q).hom := by
  rw [map_piAssembleComplex_d]
  simp

/-- The image under `F i` of the complex given by the family `C` is isomorphic to `C i`. -/
def piAssembleComplexIso [(Functor.pi' F).IsEquivalence]
    (C : ∀ i, HomologicalComplex (B i) c) (i : ι) :
    ((F i).mapHomologicalComplex c).obj (piAssembleComplex F c C) ≅ C i :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ piAssembleComplexXIso F c C i p)
    (fun p q _ ↦ piAssembleComplexXIso_comp_d F c C i p q)

/-- The morphism of complexes `X ⟶ Y` with image `g i` under each `F i`. -/
def piAssembleHom [(Functor.pi' F).IsEquivalence] {X Y : HomologicalComplex A c}
    (g : ∀ i, ((F i).mapHomologicalComplex c).obj X ⟶ ((F i).mapHomologicalComplex c).obj Y) :
    X ⟶ Y where
  f p := piPreimage F fun i ↦ (g i).f p
  comm' p q _ := pi_hom_ext F fun i ↦ by
    rw [Functor.map_comp, Functor.map_comp, map_piPreimage, map_piPreimage]
    exact (g i).comm p q

/-- The image of `piAssembleHom F c g` under `F i` is `g i`. -/
theorem map_piAssembleHom [(Functor.pi' F).IsEquivalence] {X Y : HomologicalComplex A c}
    (g : ∀ i, ((F i).mapHomologicalComplex c).obj X ⟶ ((F i).mapHomologicalComplex c).obj Y)
    (i : ι) : ((F i).mapHomologicalComplex c).map (piAssembleHom F c g) = g i := by
  ext p
  exact map_piPreimage F (fun i ↦ (g i).f p) i

/-- The homotopy between two morphisms of complexes given by homotopies between their images under
the `F i`. -/
def piAssembleHomotopy [(Functor.pi' F).IsEquivalence] {X Y : HomologicalComplex A c}
    {f g : X ⟶ Y}
    (h : ∀ i, Homotopy (((F i).mapHomologicalComplex c).map f)
      (((F i).mapHomologicalComplex c).map g)) : Homotopy f g where
  hom p q := piPreimage F fun i ↦ (h i).hom p q
  zero p q hpq := pi_hom_ext F fun i ↦ by simp [(h i).zero p q hpq]
  comm p := pi_hom_ext F fun i ↦ by
    have hc := (h i).comm p
    dsimp [dNext, prevD] at hc ⊢
    simp only [AddMonoidHom.mk'_apply, Functor.map_add, Functor.map_comp,
      map_piPreimage] at hc ⊢
    exact hc

variable [(Functor.pi' F).IsEquivalence]

/-- The functor `K(A) ⥤ ∏ i, K(B i)` is full. -/
instance full_pi'_mapHomotopyCategory :
    (Functor.pi' fun i ↦ (F i).mapHomotopyCategory c).Full where
  map_surjective {X Y} f := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    choose g hg using fun i ↦ (HomotopyCategory.quotient (B i) c).map_surjective (f i)
    refine ⟨(HomotopyCategory.quotient A c).map (piAssembleHom F c g), ?_⟩
    funext i
    change (HomotopyCategory.quotient (B i) c).map
      (((F i).mapHomologicalComplex c).map (piAssembleHom F c g)) = f i
    rw [map_piAssembleHom, hg]

/-- The functor `K(A) ⥤ ∏ i, K(B i)` is faithful. -/
instance faithful_pi'_mapHomotopyCategory :
    (Functor.pi' fun i ↦ (F i).mapHomotopyCategory c).Faithful where
  map_injective {X Y} f₁ f₂ hf := by
    obtain ⟨X⟩ := X
    obtain ⟨Y⟩ := Y
    obtain ⟨g₁, rfl⟩ := (HomotopyCategory.quotient A c).map_surjective f₁
    obtain ⟨g₂, rfl⟩ := (HomotopyCategory.quotient A c).map_surjective f₂
    exact HomotopyCategory.eq_of_homotopy _ _ (piAssembleHomotopy F c fun i ↦
      HomotopyCategory.homotopyOfEq _ _ (congrFun hf i))

/-- The functor `K(A) ⥤ ∏ i, K(B i)` is essentially surjective. -/
instance essSurj_pi'_mapHomotopyCategory :
    (Functor.pi' fun i ↦ (F i).mapHomotopyCategory c).EssSurj where
  mem_essImage Y :=
    ⟨(HomotopyCategory.quotient A c).obj (piAssembleComplex F c fun i ↦ (Y i).as),
      ⟨Pi.isoMk fun i ↦
        (HomotopyCategory.quotient (B i) c).mapIso (piAssembleComplexIso F c _ i)⟩⟩

/-- If additive functors `F i : A ⥤ B i` give an equivalence `A ⥤ ∏ i, B i`, then `K(A) ⥤ ∏ i, K(B
i)` is an equivalence. -/
instance isEquivalence_pi'_mapHomotopyCategory :
    (Functor.pi' fun i ↦ (F i).mapHomotopyCategory c).IsEquivalence where

end Homotopy

section Derived

/-- A product of classes of morphisms that respect isomorphisms respects isomorphisms. -/
instance _root_.CategoryTheory.MorphismProperty.pi_respectsIso {C : ι → Type uB}
    [∀ i, Category.{vB} (C i)] (W : ∀ i, MorphismProperty (C i)) [∀ i, (W i).RespectsIso] :
    (MorphismProperty.pi W).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e f hf i ↦ by
      have := (isIso_pi_iff e.hom).mp inferInstance i
      exact MorphismProperty.RespectsIso.precomp (W i) (e.hom i) (f i) (hf i))
    (fun e f hf i ↦ by
      have := (isIso_pi_iff e.hom).mp inferInstance i
      exact MorphismProperty.RespectsIso.postcomp (W i) (e.hom i) (f i) (hf i))

variable [Abelian A] [∀ i, Abelian (B i)] [∀ i, (F i).Additive]
  [∀ i, PreservesFiniteLimits (F i)] [∀ i, PreservesFiniteColimits (F i)]
  [(Functor.pi' F).IsEquivalence]

/-- If the `F i` are exact, a morphism of complexes of `A` is a quasi-isomorphism if and only if its
images under the `F i` are. -/
theorem quasiIso_map_iff {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    QuasiIso f ↔ ∀ i, QuasiIso (((F i).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  refine ⟨fun _ i ↦ inferInstance, fun h ↦ ?_⟩
  refine (quasiIso_iff _).2 fun n ↦ (quasiIsoAt_iff_isIso_homologyMap f n).2 ?_
  rw [← isIso_iff_of_reflects_iso _ (Functor.pi' F), isIso_pi_iff]
  intro i
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((X.sc n).mapHomologyIso (F i)) ((Y.sc n).mapHomologyIso (F i))
      (ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor A (.up ℤ) n).map f) (F i)).symm)).1
    ((quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 (h i) n))

/-- If the `F i` are exact, a morphism of `K(A)` is a quasi-isomorphism if and only if its images in
the `K(B i)` are. -/
theorem quasiIso_iff_forall_map {X Y : HomotopyCategory A (ComplexShape.up ℤ)} (f : X ⟶ Y) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f ↔
      ∀ i, HomotopyCategory.quasiIso (B i) (ComplexShape.up ℤ)
        (((F i).mapHomotopyCategory (ComplexShape.up ℤ)).map f) := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective f
  change HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map g) ↔
    ∀ i, HomotopyCategory.quasiIso (B i) (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient (B i) (ComplexShape.up ℤ)).map
        (((F i).mapHomologicalComplex (ComplexShape.up ℤ)).map g))
  simp only [HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact quasiIso_map_iff F g

variable [HasDerivedCategory A] [∀ i, HasDerivedCategory (B i)]

/-- If exact functors `F i : A ⥤ B i` give an equivalence `A ⥤ ∏ i, B i`, then `D(A) ⥤ ∏ i, D(B i)`
is an equivalence. -/
instance isEquivalence_pi'_mapDerivedCategory :
    (Functor.pi' fun i ↦ (F i).mapDerivedCategory).IsEquivalence := by
  let Φ : LocalizerMorphism (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      (MorphismProperty.pi fun i ↦ HomotopyCategory.quasiIso (B i) (ComplexShape.up ℤ)) :=
    { functor := Functor.pi' fun i ↦ (F i).mapHomotopyCategory (ComplexShape.up ℤ)
      map := fun _ _ f hf ↦ (quasiIso_iff_forall_map F f).mp hf }
  have : Φ.functor.IsEquivalence :=
    inferInstanceAs (Functor.pi' fun i ↦ (F i).mapHomotopyCategory (.up ℤ)).IsEquivalence
  have : Φ.IsInduced := ⟨by ext X Y f; exact (quasiIso_iff_forall_map F f).symm⟩
  have : Φ.IsLocalizedEquivalence := LocalizerMorphism.isLocalizedEquivalence_of_isInduced _
  have : (Functor.pi fun i ↦ (DerivedCategory.Qh : HomotopyCategory (B i) _ ⥤ _)).IsLocalization
      (MorphismProperty.pi fun i ↦ HomotopyCategory.quasiIso (B i) (ComplexShape.up ℤ)) :=
    Functor.IsLocalization.pi_of_hasLeftCalculusOfFractions _ _
  have : CatCommSq Φ.functor DerivedCategory.Qh
      (Functor.pi fun i ↦ (DerivedCategory.Qh : HomotopyCategory (B i) _ ⥤ _))
      (Functor.pi' fun i ↦ (F i).mapDerivedCategory) :=
    ⟨NatIso.pi' fun i ↦ (F i).mapDerivedCategoryFactorsh.symm⟩
  exact Φ.isEquivalence DerivedCategory.Qh
    (Functor.pi fun i ↦ (DerivedCategory.Qh : HomotopyCategory (B i) _ ⥤ _)) _

end Derived

end CategoryTheory.Functor
