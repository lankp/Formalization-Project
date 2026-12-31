/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceRestrictionFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
import Preliminaries.ModulesOnSites.Sheaf.EpiOver

/-!
# Finiteness conditions and restriction to a slice

The site is not assumed to have products.

## Main definitions

* `DCAG.SheafOfModules.SliceFinite.sliceGenerators`,
  `DCAG.SheafOfModules.SliceFinite.slicePresentation`: the restrictions of generating sections and
  of a presentation to a slice.

## Main results

* `DCAG.SheafOfModules.SliceFinite.isFinitePresentation_of_presentation`: a sheaf of modules with a
  finite presentation is of finite presentation.
* `DCAG.SheafOfModules.SliceFinite.isFiniteType_kernel_of_presentation`: the kernel of an
  epimorphism from a sheaf of modules with finitely many generators to one with a finite
  presentation is of finite type.

## References

* [Stacks Project, Tag 01BP](https://stacks.math.columbia.edu/tag/01BP)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
* [Stacks Project, Tag 00VH](https://stacks.math.columbia.edu/tag/00VH)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules Opposite

universe u v₁ u₁

namespace DCAG.SheafOfModules.SliceFinite

/-! ### Epimorphisms and finite coproducts -/

section Basic

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {Rs : Sheaf J RingCat.{u}}

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction of an epimorphism of sheaves of modules to a slice is an epimorphism. -/
instance epi_overFunctor_map {M N : SheafOfModules.{u} Rs} (p : M ⟶ N) [Epi p] (x : C) :
    Epi ((overFunctor Rs x).map p) :=
  DCAG.SheafOfModules.EpiMono.epi_over p x

variable [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction to a slice site preserves coproducts indexed by a finite type. -/
instance preservesColimitsOfShape_discrete_overFunctor (x : C) (I : Type u) [Finite I] :
    PreservesColimitsOfShape (Discrete I) (overFunctor.{u} Rs x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have := (inferInstance : PreservesFiniteCoproducts (overFunctor.{u} Rs x)).preserves n
  exact preservesColimitsOfShape_of_equiv (Discrete.equivalence e.symm) _

/-- The restriction to the slice site over `x` of the free sheaf of modules on a finite index
type, as a comparison isomorphism. -/
noncomputable def freeOverIso (x : C) (I : Type u) [Finite I] :
    (free I : SheafOfModules.{u} (Rs.over x)) ≅ (overFunctor.{u} Rs x).obj (free I) :=
  mapFreeIso (overFunctor.{u} Rs x) I (FiniteTypeKernel.unitOverIso x)

/-- The comparison `freeOverIso` sends the `i`-th basis section of the free sheaf of modules on the
slice site to the restriction of the `i`-th basis section. -/
@[reassoc (attr := simp)]
lemma ιFree_freeOverIso_hom (x : C) (I : Type u) [Finite I] (i : I) :
    ιFree i ≫ (freeOverIso (Rs := Rs) x I).hom = (overFunctor Rs x).map (ιFree i) := by
  change ιFree i ≫ (mapFreeIso (overFunctor.{u} Rs x) I (FiniteTypeKernel.unitOverIso x)).hom = _
  rw [ιFree_mapFreeIso_hom]
  exact Category.id_comp _

end Basic

/-! ### Restriction of generating sections and of a presentation -/

section Restrict

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {Rs : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M : SheafOfModules.{u} Rs}

/-- The restriction to the slice site over `x` of a finite family of generating sections. -/
noncomputable def sliceGenerators (σ : M.GeneratingSections) [σ.IsFiniteType] (x : C) :
    (M.over x).GeneratingSections where
  I := σ.I
  s := (M.over x).freeHomEquiv ((freeOverIso x σ.I).hom ≫ (overFunctor Rs x).map σ.π)
  epi := by rw [Equiv.symm_apply_apply]; exact epi_comp _ _

/-- The generating morphism of `sliceGenerators σ x` is the comparison `freeOverIso` followed by
the restriction of the generating morphism of `σ`. -/
lemma sliceGenerators_π (σ : M.GeneratingSections) [σ.IsFiniteType] (x : C) :
    (sliceGenerators σ x).π = (freeOverIso x σ.I).hom ≫ (overFunctor Rs x).map σ.π :=
  (M.over x).freeHomEquiv.symm_apply_apply _

/-- The restriction of a finite family of generating sections is finite. -/
instance sliceGenerators_isFiniteType (σ : M.GeneratingSections) [σ.IsFiniteType] (x : C) :
    (sliceGenerators σ x).IsFiniteType :=
  ⟨inferInstanceAs (Finite σ.I)⟩

/-- Local generators data pushed forward along an epimorphism, with no products on the site:
the covering is unchanged and each generating family is replaced by the family of its images. -/
noncomputable def localGeneratorsDataOfEpi {N : SheafOfModules.{u} Rs}
    (σ : M.LocalGeneratorsData) (p : M ⟶ N) [Epi p] : N.LocalGeneratorsData where
  I := σ.I
  X := σ.X
  coversTop := σ.coversTop
  generators i := (σ.generators i).ofEpi ((overFunctor Rs (σ.X i)).map p)

/-- Local generators data of finite type pushed forward along an epimorphism is of finite type. -/
instance localGeneratorsDataOfEpi_isFiniteType {N : SheafOfModules.{u} Rs}
    (σ : M.LocalGeneratorsData) (p : M ⟶ N) [Epi p] [h : σ.IsFiniteType] :
    (localGeneratorsDataOfEpi σ p).IsFiniteType where
  isFiniteType i :=
    have := h.isFiniteType i
    inferInstanceAs ((σ.generators i).ofEpi ((overFunctor Rs (σ.X i)).map p)).IsFiniteType

/-- A quotient of a sheaf of modules of finite type is of finite type. -/
theorem isFiniteType_of_epi {N : SheafOfModules.{u} Rs} (p : M ⟶ N) [Epi p]
    (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  exact { exists_localGeneratorsData :=
    Exists.intro (localGeneratorsDataOfEpi σ p) inferInstance }

/-- The restriction to the slice of the kernel of the morphism of generating sections is the kernel
of the restriction. -/
noncomputable def sliceKernelIso (σ : M.GeneratingSections) [σ.IsFiniteType] (x : C) :
    (overFunctor Rs x).obj (kernel σ.π) ≅ kernel (sliceGenerators σ x).π :=
  PreservesKernel.iso (overFunctor Rs x) σ.π ≪≫
    (kernelIsIsoComp (freeOverIso x σ.I).hom ((overFunctor Rs x).map σ.π)).symm ≪≫
      eqToIso (congrArg (fun φ : free (R := Rs.over x) σ.I ⟶ (overFunctor Rs x).obj M ↦
        kernel φ) (sliceGenerators_π σ x)).symm

/-- The restriction to the slice site over `x` of a finite presentation. -/
noncomputable def slicePresentation (P : M.Presentation) [P.IsFinite] (x : C) :
    (M.over x).Presentation where
  generators := sliceGenerators P.generators x
  relations := (sliceGenerators P.relations x).ofEpi (sliceKernelIso P.generators x).hom

/-- The restriction of a finite presentation is finite. -/
instance slicePresentation_isFinite (P : M.Presentation) [P.IsFinite] (x : C) :
    (slicePresentation P x).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite P.generators.I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite P.relations.I)⟩

/-- The quasi-coherent data on the trivial cover attached to a finite global presentation. -/
noncomputable def quasicoherentDataOfPresentation (P : M.Presentation) [P.IsFinite] :
    M.QuasicoherentData where
  I := C
  X := id
  coversTop x := GrothendieckTopology.covering_of_eq_top J <| by
    rw [Sieve.ext_iff]
    intro _ f
    simp [Sieve.top_apply]
  presentation x := slicePresentation P x

/-- The quasi-coherent data attached to a finite global presentation consists of finite
presentations. -/
instance quasicoherentDataOfPresentation_isFinitePresentation (P : M.Presentation) [P.IsFinite] :
    (quasicoherentDataOfPresentation P).IsFinitePresentation where
  isFinite_presentation x := slicePresentation_isFinite P x

/-- A sheaf of modules with a finite global presentation is of finite presentation. -/
theorem isFinitePresentation_of_presentation (P : M.Presentation) [P.IsFinite] :
    M.IsFinitePresentation :=
  ⟨⟨quasicoherentDataOfPresentation P, inferInstance⟩⟩

end Restrict

/-! ### The twice iterated slice hypotheses are not extra hypotheses -/

section Iterated

/-- For an equivalence `T`, every comma category `StructuredArrow X T` has an initial object: the
structural arrow attached to the isomorphism `T.obj (T.objPreimage X) ≅ X`. -/
theorem hasInitial_structuredArrow {D E : Type*} [Category* D] [Category* E] (T : D ⥤ E)
    [T.IsEquivalence] (X : E) : HasInitial (StructuredArrow X T) :=
  let h : IsInitial ((StructuredArrow.mapIso (T := T) (T.objObjPreimageIso X)).functor.obj
      (StructuredArrow.mk (Y := T.objPreimage X) (𝟙 (T.obj (T.objPreimage X))))) :=
    (StructuredArrow.mkIdInitial (T := T)).isInitialObj _ _
  h.hasInitial

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)

/-- Sheafification on a twice iterated slice site. `Over.iteratedSliceEquiv` identifies the site
`((J.over U).over Z)` with the site `J.over Z.left`. -/
theorem hasSheafify_iteratedSlice [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}] (U : C)
    (Z : Over U) : HasSheafify ((J.over U).over Z) AddCommGrpCat.{u} :=
  Equivalence.hasSheafify ((J.over U).over Z) (J.over Z.left) Z.iteratedSliceEquiv _

/-- On a slice of a slice of a slice, the morphisms of abelian presheaves inverted by sheafification
are the locally bijective ones. -/
theorem wEqualsLocallyBijective_iteratedSlice
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] (U : C) (Z : Over U) :
    ((J.over U).over Z).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  have hlim : ∀ X : (Over Z)ᵒᵖ,
      HasLimitsOfShape (StructuredArrow X Z.iteratedSliceEquiv.inverse.op) AddCommGrpCat.{u} :=
    fun X => { has_limit := fun _ =>
      let := hasInitial_structuredArrow Z.iteratedSliceEquiv.inverse.op X
      inferInstance }
  exact GrothendieckTopology.WEqualsLocallyBijective.transport ((J.over U).over Z)
    (J.over Z.left) Z.iteratedSliceEquiv.inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

end Iterated

/-! ### Kernels of epimorphisms -/

section Kernel

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {Rs : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism `α` of local lifts of the images of the generators of the source to the free sheaf
of modules on the generators of the target. -/
noncomputable def alphaOf {n Iγ : Type u} [Finite n] (V : C)
    (τ : Iγ → (unit (Rs.over V) ⟶ (free (R := Rs) n).over V)) :
    free (R := Rs.over V) Iγ ⟶ free (R := Rs.over V) n :=
  (freeHomEquiv _).symm fun k => (free (R := Rs.over V) n).unitHomEquiv
    (τ k ≫ (freeOverIso V n).inv)

/-- `alphaOf` is a lift of the generating morphism of the source through the presentation. -/
lemma alphaOf_spec {n Iγ : Type u} [Finite n] [Finite Iγ] {F G : SheafOfModules.{u} Rs}
    (θ : G ⟶ F) (V : C) (φ₀ : free (R := Rs) n ⟶ F) (γ₀ : free (R := Rs) Iγ ⟶ G)
    (τ : Iγ → (unit (Rs.over V) ⟶ (free (R := Rs) n).over V))
    (hτ : ∀ k, τ k ≫ φ₀.over V =
      (show unit (Rs.over V) ⟶ F.over V from (ιFree k ≫ γ₀ ≫ θ).over V)) :
    alphaOf (Rs := Rs) V τ ≫ ((freeOverIso V n).hom ≫ φ₀.over V) =
      ((freeOverIso V Iγ).hom ≫ γ₀.over V) ≫ θ.over V := by
  refine FiniteTypeKernel.free_hom_ext fun k => ?_
  simp only [Category.assoc, alphaOf, FiniteTypeKernel.ιFree_freeHomEquiv_symm_assoc,
    Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, ιFree_freeOverIso_hom_assoc]
  rw [hτ k]
  exact (overFunctor Rs V).map_comp _ _

/-- `FiniteTypeKernel.betaOf` is a lift of the presentation of the target through `θ`. -/
lemma betaOf_spec {n : Type u} [Finite n] {F G : SheafOfModules.{u} Rs} (θ : G ⟶ F) (V : C)
    (φ₀ : free (R := Rs) n ⟶ F) (υ : n → (unit (Rs.over V) ⟶ G.over V))
    (hυ : ∀ l, υ l ≫ θ.over V =
      (show unit (Rs.over V) ⟶ F.over V from (ιFree l ≫ φ₀).over V)) :
    FiniteTypeKernel.betaOf (R := Rs) V υ ≫ θ.over V = (freeOverIso V n).hom ≫ φ₀.over V := by
  refine FiniteTypeKernel.free_hom_ext fun l => ?_
  simp only [FiniteTypeKernel.betaOf, FiniteTypeKernel.ιFree_freeHomEquiv_symm_assoc,
    Equiv.symm_apply_apply,
    ιFree_freeOverIso_hom_assoc]
  rw [hυ l]
  exact (overFunctor Rs V).map_comp _ _

/-- If the images of the generators of `G` lift over `V` to the free sheaf of modules on the
generators of `F`, and these generators lift over `V` along `θ`, then finitely many sections
generate the kernel of `θ` over `V`. -/
lemma exists_generatingSections_over {F G : SheafOfModules.{u} Rs}
    (P : F.Presentation) [P.IsFinite] (gs : G.GeneratingSections) [gs.IsFiniteType]
    (θ : G ⟶ F) (V : C)
    (τ : gs.I → (unit (Rs.over V) ⟶ (free (R := Rs) P.generators.I).over V))
    (hτ : ∀ k, τ k ≫ (P.generators.π).over V =
      (show unit (Rs.over V) ⟶ F.over V from (ιFree k ≫ gs.π ≫ θ).over V))
    (υ : P.generators.I → (unit (Rs.over V) ⟶ G.over V))
    (hυ : ∀ l, υ l ≫ θ.over V =
      (show unit (Rs.over V) ⟶ F.over V from (ιFree l ≫ P.generators.π).over V)) :
    ∃ σ : ((kernel θ).over V).GeneratingSections, Finite σ.I := by
  set PV := slicePresentation P V with hPV
  set gsV := sliceGenerators gs V with hgsV
  have hα : alphaOf (Rs := Rs) V τ ≫ PV.generators.π = gsV.π ≫ θ.over V := by
    simp only [PV, gsV, slicePresentation, sliceGenerators_π]
    exact alphaOf_spec θ V _ _ τ hτ
  have hβ : FiniteTypeKernel.betaOf (R := Rs) V υ ≫ θ.over V = PV.generators.π := by
    simp only [PV, slicePresentation, sliceGenerators_π]
    exact betaOf_spec θ V _ υ hυ
  have hχφ : ((freeHomEquiv _).symm PV.relations.s ≫ kernel.ι PV.generators.π) ≫
      PV.generators.π = 0 := by simp
  have h1 : Finite PV.relations.I := inferInstanceAs (Finite P.relations.I)
  have h2 : Finite gsV.I := inferInstanceAs (Finite gs.I)
  refine ⟨GeneratingSections.equivOfIso (PreservesKernel.iso (overFunctor Rs V) θ).symm
    (FiniteTypeKernel.generatingSectionsKernel
      ((freeHomEquiv _).symm PV.relations.s ≫ kernel.ι PV.generators.π) gsV.π
      (alphaOf (Rs := Rs) V τ) (FiniteTypeKernel.betaOf (R := Rs) V υ) PV.generators.π (θ.over V)
      hχφ hα hβ PV.isColimit), ?_⟩
  exact inferInstanceAs (Finite (PV.relations.I ⊕ gsV.I))

/-- The kernel of an epimorphism `θ : G ⟶ F` is of finite type if `F` has a finite presentation and
`G` is generated by finitely many global sections. -/
theorem isFiniteType_kernel_of_presentation {F G : SheafOfModules.{u} Rs}
    (P : F.Presentation) [P.IsFinite] (gs : G.GeneratingSections) [gs.IsFiniteType]
    (θ : G ⟶ F) [Epi θ] : (kernel θ).IsFiniteType := by
  classical
  have hcover : J.CoversTop (Subtype.val :
      { V : C // ∃ σ : ((kernel θ).over V).GeneratingSections, Finite σ.I } → C) := by
    intro Y
    choose S₁ hS₁ hlift₁ using fun k : gs.I =>
      FiniteTypeKernel.exists_lift_over_of_epi P.generators.π (ιFree k ≫ gs.π ≫ θ) Y
    choose S₂ hS₂ hlift₂ using fun l : P.generators.I =>
      FiniteTypeKernel.exists_lift_over_of_epi θ (ιFree l ≫ P.generators.π) Y
    refine J.superset_covering ?_
      (J.intersection_covering (FiniteTypeKernel.iInf_mem J _ hS₁)
        (FiniteTypeKernel.iInf_mem J _ hS₂))
    intro V g hg
    obtain ⟨hg₁, hg₂⟩ := hg
    rw [FiniteTypeKernel.iInf_apply] at hg₁ hg₂
    choose τ hτ using fun k => hlift₁ k g (hg₁ k)
    choose υ hυ using fun l => hlift₂ l g (hg₂ l)
    exact (Sieve.mem_ofObjects_iff _ g).2
      ⟨⟨V, exists_generatingSections_over P gs θ V τ hτ υ hυ⟩, ⟨𝟙 V⟩⟩
  exact ⟨⟨{ I := { V : C // ∃ σ : ((kernel θ).over V).GeneratingSections, Finite σ.I }
            X := Subtype.val
            coversTop := hcover
            generators := fun i => i.2.choose }, ⟨fun i => ⟨i.2.choose_spec⟩⟩⟩⟩

end Kernel

end DCAG.SheafOfModules.SliceFinite

end
