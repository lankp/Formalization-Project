/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexAlongASliceFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexOnTheSlice

/-!
# The Čech complex along a functor of slices

Let `{U_i ⟶ X}` be a family of morphisms of `C`, let `{V_j ⟶ Y}` be a family of morphisms of `D`,
and let `v : C/X ⥤ D/Y` be a functor. A map `s` of the index sets with morphisms
`v(U_i) ⟶ V_{s(i)}` over `Y` gives morphisms
`v(U_{i_0} ×_X ⋯ ×_X U_{i_p}) ⟶ V_{s(i_0)} ×_Y ⋯ ×_Y V_{s(i_p)}`, and so, for every presheaf `P` on
`D/Y`, a morphism from the Čech complex of `P` for `{V_j ⟶ Y}` to the Čech complex of `v ⋙ P` for
`{U_i ⟶ X}`.

## Main definitions

* `DCAG.CechSite.cechProductMapAlong`: the morphism between the iterated fibre products.
* `DCAG.CechSite.sliceCechComplexMapAlong`: the morphism of Čech complexes.
* `DCAG.CechSite.sliceCechComplexIsoAlong`: the isomorphism of Čech complexes, if `s` is bijective
  and the morphisms of the fibre products are isomorphisms.
* `DCAG.CechSite.sliceImageFamily`: the family `{v(U_i) ⟶ Y}`.
* `DCAG.CechSite.cechProductMapOfSliceFunctor`: the morphism from `v(U_{i_0} ×_X ⋯ ×_X U_{i_p})` to
  `v(U_{i_0}) ×_Y ⋯ ×_Y v(U_{i_p})`.
* `DCAG.CechSite.sliceCechComplexIsoOfSliceFunctor`: the isomorphism of the Čech complex of `P` for
  `{v(U_i) ⟶ Y}` with that of `v ⋙ P` for `{U_i ⟶ X}`, if `v` preserves the fibre products.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public section

universe t w w' v v₂ v' u u₂ u'

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] {X : C} (E : PreZeroHypercover.{w} X)
  {D : Type u₂} [Category.{v₂} D] {Y : D}

section Products

variable {C : Type*} [Category* C] {D : Type*} [Category* D] (v : C ⥤ D)
  {A : Type*} [Category* A] [HasProducts.{w} A] [HasProducts.{w'} A] (P : Dᵒᵖ ⥤ A)

/-- Let `(X_i)` and `(Y_j)` be families of objects of `C` and `D`. A map `f` of the index sets and
morphisms `v(X_i) ⟶ Y_{f(i)}` give a morphism `∏_j P(Y_j) ⟶ ∏_i P(v(X_i))`. -/
noncomputable def piMapAlong {I : Type w} {J : Type w'} {X : I → C} {Y : J → D} (f : I → J)
    (φ : ∀ i, v.obj (X i) ⟶ Y (f i)) :
    (∏ᶜ fun j ↦ P.obj (op (Y j))) ⟶ ∏ᶜ fun i ↦ P.obj (op (v.obj (X i))) :=
  Pi.lift fun i ↦ Pi.π _ (f i) ≫ P.map (φ i).op

/-- The factor of index `i` of `piMapAlong f φ` is the factor of index `f i` followed by
`P(φ i)`. -/
@[reassoc (attr := simp)]
lemma piMapAlong_comp_π {I : Type w} {J : Type w'} {X : I → C} {Y : J → D} (f : I → J)
    (φ : ∀ i, v.obj (X i) ⟶ Y (f i)) (i : I) :
    piMapAlong.{w, w'} v P f φ ≫ Pi.π _ i = Pi.π _ (f i) ≫ P.map (φ i).op :=
  Pi.lift_comp_π _ _

/-- The morphism `piMapAlong` is natural in the families. -/
lemma piMapAlong_naturality {I I' : Type w} {J J' : Type w'} {X : I → C} {X' : I' → C} {Y : J → D}
    {Y' : J' → D} (f : I → J) (φ : ∀ i, v.obj (X i) ⟶ Y (f i)) (f' : I' → J')
    (φ' : ∀ i, v.obj (X' i) ⟶ Y' (f' i)) (g : I' → I) (γ : ∀ i, X' i ⟶ X (g i)) (g' : J' → J)
    (γ' : ∀ j, Y' j ⟶ Y (g' j))
    (h : ∀ i, Pi.π (fun j ↦ P.obj (op (Y j))) (g' (f' i)) ≫ P.map (φ' i ≫ γ' (f' i)).op =
      Pi.π (fun j ↦ P.obj (op (Y j))) (f (g i)) ≫ P.map (v.map (γ i) ≫ φ (g i)).op) :
    (Pi.lift fun j ↦ Pi.π (fun j ↦ P.obj (op (Y j))) (g' j) ≫ P.map (γ' j).op) ≫
        piMapAlong.{w, w'} v P f' φ' =
      piMapAlong.{w, w'} v P f φ ≫ Pi.lift fun i ↦
        Pi.π (fun i ↦ P.obj (op (v.obj (X i)))) (g i) ≫ P.map (v.map (γ i)).op :=
  Pi.hom_ext _ _ fun i ↦ by simpa using h i

/-- If `f` is bijective and every `φ i` is an isomorphism, then `piMapAlong f φ` is one. -/
lemma isIso_piMapAlong {I : Type w} {J : Type w'} {X : I → C} {Y : J → D} (f : I → J)
    (φ : ∀ i, v.obj (X i) ⟶ Y (f i)) (hf : Function.Bijective f) (hφ : ∀ i, IsIso (φ i)) :
    IsIso (piMapAlong.{w, w'} v P f φ) := by
  have : piMapAlong.{w, w'} v P f φ =
      (Pi.whiskerEquiv (Equiv.ofBijective f hf) fun i ↦ P.mapIso (asIso (φ i)).op).inv :=
    Pi.hom_ext _ _ fun i ↦ by simp [Pi.whiskerEquiv]
  rw [this]
  infer_instance

end Products

section Along

variable (G : PreZeroHypercover.{w'} Y) (v : Over X ⥤ Over Y) (s : E.I₀ → G.I₀)
  (h : ∀ i, v.obj (Over.mk (E.f i)) ⟶ Over.mk (G.f (s i)))

/-- The morphism `v(U_{i_0} ×_X ⋯ ×_X U_{i_p}) ⟶ V_{s(i_0)} ×_Y ⋯ ×_Y V_{s(i_p)}` given by morphisms
`v(U_i) ⟶ V_{s(i)}`. -/
noncomputable def cechProductMapAlong {α : Type*} (i : α → E.I₀)
    [HasProduct fun a ↦ Over.mk (E.f (i a))] [HasProduct fun a ↦ Over.mk (G.f (s (i a)))] :
    v.obj (∏ᶜ fun a ↦ Over.mk (E.f (i a))) ⟶ ∏ᶜ fun a ↦ Over.mk (G.f (s (i a))) :=
  Pi.lift fun a ↦ v.map (Pi.π _ a) ≫ h (i a)

/-- The projection of index `a` of `cechProductMapAlong` is `v(U_(i a)) ⟶ V_(s(i a))` after the
projection of index `a`. -/
@[reassoc (attr := simp)]
lemma cechProductMapAlong_comp_π {α : Type*} (i : α → E.I₀)
    [HasProduct fun a ↦ Over.mk (E.f (i a))] [HasProduct fun a ↦ Over.mk (G.f (s (i a)))] (a : α) :
    cechProductMapAlong E G v s h i ≫ Pi.π (fun a ↦ Over.mk (G.f (s (i a)))) a =
      v.map (Pi.π _ a) ≫ h (i a) :=
  Pi.lift_comp_π _ _

/-- If `v` preserves the fibre product and the morphisms `v(U_i) ⟶ V_{s(i)}` are isomorphisms, then
so is the morphism of the fibre products. -/
lemma isIso_cechProductMapAlong {α : Type*} (i : α → E.I₀)
    [HasProduct fun a ↦ Over.mk (E.f (i a))] [HasProduct fun a ↦ Over.mk (G.f (s (i a)))]
    [PreservesLimit (Discrete.functor fun a ↦ Over.mk (E.f (i a))) v] [∀ i, IsIso (h i)] :
    IsIso (cechProductMapAlong E G v s h i) := by
  let e := (isLimitFanMkObjOfIsLimit v _ _
    (productIsProduct fun a ↦ Over.mk (E.f (i a)))).conePointsIsoOfNatIso
      (productIsProduct fun a ↦ Over.mk (G.f (s (i a))))
      (Discrete.natIso fun a ↦ asIso (h (i a.as)))
  have he : cechProductMapAlong E G v s h i = e.hom := Pi.hom_ext _ _ fun a ↦ by
    have := IsLimit.conePointsIsoOfNatIso_hom_comp (isLimitFanMkObjOfIsLimit v _ _
      (productIsProduct fun a ↦ Over.mk (E.f (i a))))
      (productIsProduct fun a ↦ Over.mk (G.f (s (i a))))
      (Discrete.natIso fun a ↦ asIso (h (i a.as))) ⟨a⟩
    simpa [e] using this.symm
  rw [he]
  infer_instance

/-- The morphism `cechProductMapAlong` is compatible with the morphisms between fibre products that
a map of index sets gives. -/
lemma cechProductMapAlong_naturality {α β : Type*} (g : α → β) (i : β → E.I₀)
    [HasProduct fun b ↦ Over.mk (E.f (i b))] [HasProduct fun a ↦ Over.mk (E.f (i (g a)))]
    [HasProduct fun b ↦ Over.mk (G.f (s (i b)))] [HasProduct fun a ↦ Over.mk (G.f (s (i (g a))))] :
    v.map (Pi.lift fun a ↦ Pi.π (fun b ↦ Over.mk (E.f (i b))) (g a)) ≫
        cechProductMapAlong E G v s h (fun a ↦ i (g a)) =
      cechProductMapAlong E G v s h i ≫
        Pi.lift fun a ↦ Pi.π (fun b ↦ Over.mk (G.f (s (i b)))) (g a) :=
  Pi.hom_ext _ _ fun a ↦ by simp [← Functor.map_comp_assoc]

variable [hE : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct fun a ↦ Over.mk (E.f (i a))]
  [hG : ∀ (n : ℕ) (j : Fin (n + 1) → G.I₀), HasProduct fun a ↦ Over.mk (G.f (j a))]
  {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [HasProducts.{w'} A]

/-- The morphism of cosimplicial objects given by the morphisms of the iterated fibre products. -/
noncomputable def sliceCechCosimplicialMapAlong (P : (Over Y)ᵒᵖ ⥤ A) :
    sliceCechCosimplicialObject G P ⟶ sliceCechCosimplicialObject E (v.op ⋙ P) where
  app n := piMapAlong.{w, w'} v P (s ∘ ·) fun i : ToType n → E.I₀ ↦ cechProductMapAlong E G v s h i
  naturality _ m f := piMapAlong_naturality.{w, w'} v P _ _ _ _ _
    (cechFormalCoproductMap E f.toOrderHom.toFun).φ _
    (cechFormalCoproductMap G f.toOrderHom.toFun).φ fun i : ToType m → E.I₀ ↦
      congrArg (fun g ↦ _ ≫ P.map (Quiver.Hom.op g))
        (cechProductMapAlong_naturality E G v s h f.toOrderHom.toFun i).symm

section Preadditive

variable [Preadditive A]

/-- The morphism from the Čech complex of `P` for `{V_j ⟶ Y}` to the Čech complex of `v ⋙ P` for
`{U_i ⟶ X}` given by morphisms `v(U_i) ⟶ V_{s(i)}` over `Y`. -/
noncomputable def sliceCechComplexMapAlong (P : (Over Y)ᵒᵖ ⥤ A) :
    sliceCechComplex G P ⟶ sliceCechComplex E (v.op ⋙ P) :=
  (AlgebraicTopology.alternatingCofaceMapComplex A).map (sliceCechCosimplicialMapAlong E G v s h P)

/-- The factor of index `i` of `sliceCechComplexMapAlong` is the factor of index `s ∘ i` followed by
the restriction along `cechProductMapAlong`. -/
@[reassoc]
lemma sliceCechComplexMapAlong_f_comp_π (P : (Over Y)ᵒᵖ ⥤ A) (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    (sliceCechComplexMapAlong E G v s h P).f n ≫
        Pi.π (fun i : Fin (n + 1) → E.I₀ ↦
          P.obj (op (v.obj (∏ᶜ fun a ↦ Over.mk (E.f (i a)))))) i =
      Pi.π (fun j : Fin (n + 1) → G.I₀ ↦ P.obj (op (∏ᶜ fun a ↦ Over.mk (G.f (j a))))) (s ∘ i) ≫
        P.map (cechProductMapAlong E G v s h i).op :=
  Pi.lift_comp_π _ _

/-- If `s` is bijective and the morphisms of the iterated fibre products are isomorphisms, then the
two Čech complexes are isomorphic. -/
noncomputable def sliceCechComplexIsoAlong (P : (Over Y)ᵒᵖ ⥤ A) (hs : Function.Bijective s)
    (hiso : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), IsIso (cechProductMapAlong E G v s h i)) :
    sliceCechComplex G P ≅ sliceCechComplex E (v.op ⋙ P) :=
  have (n : ℕ) : IsIso ((sliceCechComplexMapAlong E G v s h P).f n) :=
    isIso_piMapAlong.{w, w'} v P (fun i : Fin (n + 1) → E.I₀ ↦ s ∘ i) _ hs.comp_left (hiso n)
  have := HomologicalComplex.Hom.isIso_of_components (sliceCechComplexMapAlong E G v s h P)
  asIso (sliceCechComplexMapAlong E G v s h P)

end Preadditive

end Along

/-! ### The image of a family under a functor of slices -/

variable (v : Over X ⥤ Over Y)

/-- The family `{v(U_i) ⟶ Y}`. -/
@[implicit_reducible]
def sliceImageFamily : PreZeroHypercover.{w} Y where
  I₀ := E.I₀
  X i := (v.obj (Over.mk (E.f i))).left
  f i := (v.obj (Over.mk (E.f i))).hom

variable [hE : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct fun a ↦ Over.mk (E.f (i a))]
  [hEv : ∀ (n : ℕ) (i : Fin (n + 1) → (sliceImageFamily E v).I₀),
    HasProduct fun a ↦ Over.mk ((sliceImageFamily E v).f (i a))]

/-- The morphism `v(U_{i_0} ×_X ⋯ ×_X U_{i_p}) ⟶ v(U_{i_0}) ×_Y ⋯ ×_Y v(U_{i_p})`. -/
noncomputable def cechProductMapOfSliceFunctor (n : ℕ) (i : Fin (n + 1) → E.I₀) :
    v.obj (∏ᶜ fun a ↦ Over.mk (E.f (i a))) ⟶
      ∏ᶜ fun a ↦ Over.mk ((sliceImageFamily E v).f (i a)) :=
  cechProductMapAlong E (sliceImageFamily E v) v id (fun _ ↦ 𝟙 _) i

/-- If `v` preserves the iterated fibre product, then the morphism to the fibre product of the
images is an isomorphism. -/
theorem isIso_cechProductMapOfSliceFunctor (n : ℕ) (i : Fin (n + 1) → E.I₀)
    [PreservesLimit (Discrete.functor fun a ↦ Over.mk (E.f (i a))) v] :
    IsIso (cechProductMapOfSliceFunctor E v n i) :=
  isIso_cechProductMapAlong E (sliceImageFamily E v) v id (fun _ ↦ 𝟙 _) i

/-- If `v` preserves the iterated fibre products of the family, then the Čech complex of `P` for
`{v(U_i) ⟶ Y}` is isomorphic to the Čech complex of `v ⋙ P` for `{U_i ⟶ X}`. -/
noncomputable def sliceCechComplexIsoOfSliceFunctor {A : Type u'} [Category.{v'} A] [Preadditive A]
    [HasProducts.{w} A] (P : (Over Y)ᵒᵖ ⥤ A)
    (h : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), IsIso (cechProductMapOfSliceFunctor E v n i)) :
    sliceCechComplex (sliceImageFamily E v) P ≅ sliceCechComplex E (v.op ⋙ P) :=
  sliceCechComplexIsoAlong E (sliceImageFamily E v) v id (fun _ ↦ 𝟙 _) P Function.bijective_id h

section Abelian

variable {A : Type u'} [Category.{v'} A] [Abelian A] [HasProducts.{w} A]

/-- If `v` preserves the iterated fibre products of the family, then the Čech cohomology of `P` for
`{v(U_i) ⟶ Y}` is isomorphic to the Čech cohomology of `v ⋙ P` for `{U_i ⟶ X}`. -/
noncomputable def sliceCechCohomologyIsoOfSliceFunctor (P : (Over Y)ᵒᵖ ⥤ A)
    (h : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), IsIso (cechProductMapOfSliceFunctor E v n i))
    (p : ℕ) :
    sliceCechCohomology (sliceImageFamily E v) P p ≅ sliceCechCohomology E (v.op ⋙ P) p :=
  (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) p).mapIso
    (sliceCechComplexIsoOfSliceFunctor E v P h)

/-- If `v` preserves the iterated fibre products of the family and the Čech cohomology of `P` for
`{v(U_i) ⟶ Y}` vanishes in degree `p`, then so does that of `v ⋙ P` for `{U_i ⟶ X}`. -/
theorem isZero_sliceCechCohomology_of_isZero_of_sliceFunctor (P : (Over Y)ᵒᵖ ⥤ A)
    (h : ∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), IsIso (cechProductMapOfSliceFunctor E v n i))
    (p : ℕ) (hp : IsZero (sliceCechCohomology (sliceImageFamily E v) P p)) :
    IsZero (sliceCechCohomology E (v.op ⋙ P) p) :=
  hp.of_iso (sliceCechCohomologyIsoOfSliceFunctor E v P h p).symm

end Abelian

end DCAG.CechSite
