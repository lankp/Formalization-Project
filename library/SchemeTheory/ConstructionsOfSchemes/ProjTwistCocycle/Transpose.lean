/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCocycle/Transpose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.PushforwardCocycle
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic

/-!
# The adjoint form of the cocycle condition for the twists

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `W ⊆ W' ⊆ U` affine opens. The
isomorphisms of the pullbacks of `𝒪(n)` between `Proj A(U)`, `Proj A(W')` and `Proj A(W)` satisfy
the cocycle condition of [Stacks, Tag 01MZ] if the adjoint morphisms to the direct images do.

## Main definitions

* `legTranspose`: the composite of the adjoints of `a : ψ^* M ⟶ P` and `b : φ^* P ⟶ N`, for `φ ≫ ψ =
  g`.
* `twistTranspose`: the composite of the adjoint of `θ : q^* M ⟶ ι^* N` and the adjoint of `p^* ι^*
  N ≅ N`, for `p ≫ q = g` and `p ≫ ι = 𝟙`.
* `legComposite`: the composite `M ⟶ ψ_* P ⟶ ψ_* φ_* N ≅ g_* N` for `φ ≫ ψ = g`.
* `twistTrivialisation`: the morphism from the restriction of `N` along `ι` to `p_* N`, for `p ≫ ι =
  𝟙`.

## Main results

* `hom_ext_of_transpose`: two morphisms from `F M` to `N` are equal if their adjoints are.
* `transpose_legComp`: for `φ ≫ ψ = g`, the adjoint of `g^* M ≅ φ^* ψ^* M ⟶ φ^* P ⟶ N` is the
  composite of the adjoints of the two morphisms.
* `transpose_projInclusionTwistIso`: for affine opens `U ⊆ V`, the adjoint of the isomorphism of the
  pullback of `𝒪(n)` with `𝒪(n)` on `Proj A(U)` is `twistTranspose` of the morphism of the twists
  for the restriction map `A(V) ⟶ A(U)`.
* `legTranspose_eq_legComposite`: the morphism `legTranspose` is `legComposite` of the two adjoints.
* `cocycle_of_legComposite`: morphisms from pullbacks satisfy the cocycle condition if their
  adjoints do.
* `twistTrivialisation_app_preimage`: on sections over `W`, restriction followed by
  `twistTrivialisation` is the isomorphism `N ≅ (p ≫ ι)_* N`.
* `preimage_eq_image`: if `p ≫ ι = 𝟙` for an open immersion `ι`, the inverse image of an open under
  `p` is its image under `ι`.
* `transpose_congrTail`: for `p ≫ ι = 𝟙`, the adjoint of `(p ≫ ι)^* N ≅ N` is the isomorphism `N ≅
  (p ≫ ι)_* N`.
* `transpose_twistTail`: for `p ≫ ι = 𝟙`, the unit `N ⟶ ι_* ι^* N` followed by `ι_*` of the adjoint
  of `p^* ι^* N ≅ N` is the isomorphism `N ≅ (p ≫ ι)_* N`.
* `twistTranspose_eq`: for a homomorphism `ψ` of graded rings, `twistTranspose` of the morphism of
  the twists [Stacks, Tag 01MY] is the composite of `twistPushforwardMap` and `twistTrivialisation`.
* `isCocycle_of_transpose`: if the adjoints of the isomorphisms of the twists for affine opens `W ⊆
  W' ⊆ U` satisfy the cocycle condition, so do the isomorphisms.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.ProjTwistTheta
open DCAG.AlgebraicGeometry.PullbackUnit
open DCAG.AlgebraicGeometry.PushforwardCocycle
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ProjTwistCocycle

universe u

/-! ### The adjoint of a composite -/

section General

variable {X Z Y : Scheme.{u}}

/-- Two morphisms from `F M` to `N` are equal if their adjoints are. -/
theorem hom_ext_of_transpose {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {M : C} {N : D} {a b : F.obj M ⟶ N}
    (hab : adj.unit.app M ≫ G.map a = adj.unit.app M ≫ G.map b) : a = b := by
  refine (adj.homEquiv M N).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact hab

variable (φ : X ⟶ Z) (ψ : Z ⟶ Y) (g : X ⟶ Y) (hg : φ ≫ ψ = g)
  (M : Y.Modules) (P : Z.Modules) (N : X.Modules)
  (a : (Scheme.Modules.pullback ψ).obj M ⟶ P)
  (b : (Scheme.Modules.pullback φ).obj P ⟶ N)

/-- The composite `M ⟶ ψ_* P ⟶ ψ_* φ_* N ≅ g_* N` for `φ ≫ ψ = g`. -/
def legComposite (s : M ⟶ (Scheme.Modules.pushforward ψ).obj P)
    (t : P ⟶ (Scheme.Modules.pushforward φ).obj N) :
    M ⟶ (Scheme.Modules.pushforward g).obj N :=
  (s ≫ (Scheme.Modules.pushforward ψ).map t) ≫
    (Scheme.Modules.pushforwardCongr hg).hom.app N

/-- The composite of the adjoints of `a : ψ^* M ⟶ P` and `b : φ^* P ⟶ N`, for `φ ≫ ψ = g`. -/
def legTranspose : M ⟶ (Scheme.Modules.pushforward g).obj N :=
  legComposite φ ψ g hg M P N (transpose ψ M a) (transpose φ P b)

/-- The morphism `legTranspose` is `legComposite` of the two adjoints. -/
theorem legTranspose_eq_legComposite :
    legTranspose φ ψ g hg M P N a b =
      legComposite φ ψ g hg M P N (transpose ψ M a) (transpose φ P b) :=
  rfl

/-- A morphism `u : R ⟶ P` can be moved from the first to the second morphism of `legComposite`. -/
theorem legComposite_comp_map (R : Z.Modules)
    (s : M ⟶ (Scheme.Modules.pushforward ψ).obj R) (u : R ⟶ P)
    (t : P ⟶ (Scheme.Modules.pushforward φ).obj N) :
    legComposite φ ψ g hg M P N (s ≫ (Scheme.Modules.pushforward ψ).map u) t =
      legComposite φ ψ g hg M R N s (u ≫ t) := by
  rw [legComposite, legComposite, Functor.map_comp, Category.assoc]

/-- For `φ ≫ ψ = g`, the adjoint of `g^* M ≅ φ^* ψ^* M ⟶ φ^* P ⟶ N` is the composite of the adjoints
of the two morphisms. -/
theorem transpose_legComp :
    transpose g M ((Scheme.Modules.pullbackCongr hg).inv.app M ≫
        (Scheme.Modules.pullbackComp φ ψ).inv.app M ≫
        (Scheme.Modules.pullback φ).map a ≫ b) =
      legTranspose φ ψ g hg M P N a b :=
  (transpose_cocycle φ ψ g hg M P N a b _ rfl).symm.trans (Category.assoc _ _ _).symm

end General

/-! ### The adjoint of the isomorphism of the twists -/

section Twist

variable {X D Y : Scheme.{u}} (p : X ⟶ D) (q : D ⟶ Y) (ι : D ⟶ X) (g : X ⟶ Y)
  (hg : p ≫ q = g) (hpi : p ≫ ι = 𝟙 X) (M : Y.Modules) (N : X.Modules)
  (θ : (Scheme.Modules.pullback q).obj M ⟶ (Scheme.Modules.pullback ι).obj N)

/-- The composite of the adjoint of `θ : q^* M ⟶ ι^* N` and the adjoint of `p^* ι^* N ≅ N`, for `p ≫
q = g` and `p ≫ ι = 𝟙`. -/
def twistTranspose : M ⟶ (Scheme.Modules.pushforward g).obj N :=
  legTranspose p q g hg M ((Scheme.Modules.pullback ι).obj N) N θ
    ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
      (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
      (Scheme.Modules.pullbackId X).hom.app N)

/-- The adjoint of `g^* M ≅ p^* q^* M ⟶ p^* ι^* N ≅ N` is `twistTranspose`. -/
theorem transpose_sixFold :
    transpose g M
        ((Scheme.Modules.pullbackCongr hg).inv.app M ≫
          (Scheme.Modules.pullbackComp p q).inv.app M ≫
          (Scheme.Modules.pullback p).map θ ≫
          (Scheme.Modules.pullbackComp p ι).hom.app N ≫
          (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
          (Scheme.Modules.pullbackId X).hom.app N) =
      twistTranspose p q ι g hg hpi M N θ :=
  transpose_legComp p q g hg M ((Scheme.Modules.pullback ι).obj N) N θ
    ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
      (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
      (Scheme.Modules.pullbackId X).hom.app N)

/-- The isomorphism `(p ≫ ι)^* N ≅ p^* ι^* N` followed by its inverse is the identity. -/
private theorem comp_inv_map_id_comp_hom_comp {Z : X.Modules}
    (r : (Scheme.Modules.pullback (p ≫ ι)).obj N ⟶ Z) :
    (Scheme.Modules.pullbackComp p ι).inv.app N ≫
        (Scheme.Modules.pullback p).map (𝟙 ((Scheme.Modules.pullback ι).obj N)) ≫
        (Scheme.Modules.pullbackComp p ι).hom.app N ≫ r = r := by
  refine Eq.trans (whisker_eq _ ((eq_whisker (CategoryTheory.Functor.map_id _ _) _).trans
    (Category.id_comp _))) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((eq_whisker (Iso.inv_hom_id_app (Scheme.Modules.pullbackComp p ι) N) _).trans
      (Category.id_comp _))

/-- For `p ≫ ι = 𝟙`, the adjoint of `(p ≫ ι)^* N ≅ N` is the isomorphism `N ≅ (p ≫ ι)_* N`. -/
theorem transpose_congrTail :
    transpose (p ≫ ι) N
        ((Scheme.Modules.pullbackCongr hpi).hom.app N ≫
          (Scheme.Modules.pullbackId X).hom.app N) =
      (Scheme.Modules.pushforwardCongr hpi).inv.app N := by
  have hid : (Adjunction.id (C := X.Modules)).unit.app N =
      𝟙 ((Scheme.Modules.pushforward (𝟙 X)).obj N) := rfl
  rw [transpose]
  refine Eq.trans (whisker_eq _ (Functor.map_comp _ _ _)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker (unit_comp_map_pullbackCongr_hom hpi N) _) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (whisker_eq _
    (((Scheme.Modules.pushforwardCongr hpi).inv.naturality _).symm)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker (unit_comp_map_pullbackId_hom X N) _) ?_
  refine Eq.trans (eq_whisker hid _) ?_
  exact Category.id_comp ((Scheme.Modules.pushforwardCongr hpi).inv.app N)

/-- For `p ≫ ι = 𝟙`, the unit `N ⟶ ι_* ι^* N` followed by `ι_*` of the adjoint of `p^* ι^* N ≅ N` is
the isomorphism `N ≅ (p ≫ ι)_* N`. -/
theorem transpose_twistTail :
    transpose ι N (𝟙 ((Scheme.Modules.pullback ι).obj N)) ≫
        (Scheme.Modules.pushforward ι).map
          (transpose p ((Scheme.Modules.pullback ι).obj N)
            ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
              (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
              (Scheme.Modules.pullbackId X).hom.app N)) =
      (Scheme.Modules.pushforwardCongr hpi).inv.app N := by
  have hrefl : (Scheme.Modules.pullbackCongr (rfl : p ≫ ι = p ≫ ι)).inv.app N =
      𝟙 ((Scheme.Modules.pullback (p ≫ ι)).obj N) := rfl
  have hcoc : (Scheme.Modules.pullbackCongr (rfl : p ≫ ι = p ≫ ι)).inv.app N ≫
        (Scheme.Modules.pullbackComp p ι).inv.app N ≫
        (Scheme.Modules.pullback p).map (𝟙 ((Scheme.Modules.pullback ι).obj N)) ≫
        ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
          (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
          (Scheme.Modules.pullbackId X).hom.app N) =
      (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
        (Scheme.Modules.pullbackId X).hom.app N :=
    (eq_whisker hrefl _).trans ((Category.id_comp _).trans
      (comp_inv_map_id_comp_hom_comp p ι N _))
  have hstep := transpose_cocycle p ι (p ≫ ι) rfl N ((Scheme.Modules.pullback ι).obj N) N
    (𝟙 ((Scheme.Modules.pullback ι).obj N))
    ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
      (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
      (Scheme.Modules.pullbackId X).hom.app N)
    ((Scheme.Modules.pullbackCongr hpi).hom.app N ≫
      (Scheme.Modules.pullbackId X).hom.app N) hcoc
  rw [pushforwardCongr_refl_hom_app] at hstep
  exact ((whisker_eq _ (Category.comp_id _)).symm.trans hstep).trans (transpose_congrTail p ι hpi N)

/-! ### The morphism from the restriction to the direct image -/

section Trivialisation

variable [IsOpenImmersion ι]

include hpi in
/-- If `p ≫ ι = 𝟙` for an open immersion `ι`, the inverse image of an open under `p` is its image
under `ι`. -/
theorem preimage_eq_image (T : D.Opens) : p ⁻¹ᵁ T = ι ''ᵁ T := by
  have h1 : p ⁻¹ᵁ T = (p ≫ ι) ⁻¹ᵁ (ι ''ᵁ T) := by
    rw [Scheme.Hom.comp_preimage, ι.preimage_image_eq]
  rw [h1, hpi]
  simp

/-- The morphism from the restriction of `N` along `ι` to `p_* N`, for `p ≫ ι = 𝟙`. -/
def twistTrivialisation :
    (Scheme.Modules.restrictFunctor ι).obj N ⟶ (Scheme.Modules.pushforward p).obj N :=
  (Scheme.Modules.restrictFunctorIsoPullback ι).hom.app N ≫
    transpose p ((Scheme.Modules.pullback ι).obj N)
      ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
        (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
        (Scheme.Modules.pullbackId X).hom.app N)

/-- The unit `N ⟶ ι_* (N|_D)` followed by `ι_*` of `twistTrivialisation` is the isomorphism `N ≅ (p
≫ ι)_* N`. -/
theorem restrictUnit_comp_map_twistTrivialisation :
    (Scheme.Modules.restrictAdjunction ι).unit.app N ≫
        (Scheme.Modules.pushforward ι).map (twistTrivialisation p ι hpi N) =
      (Scheme.Modules.pushforwardCongr hpi).inv.app N := by
  have htid : transpose ι N (𝟙 ((Scheme.Modules.pullback ι).obj N)) =
      (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N := by
    rw [transpose, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine Eq.trans (whisker_eq _ (Functor.map_comp (Scheme.Modules.pushforward ι)
    ((Scheme.Modules.restrictFunctorIsoPullback ι).hom.app N)
    (transpose p ((Scheme.Modules.pullback ι).obj N)
      ((Scheme.Modules.pullbackComp p ι).hom.app N ≫
        (Scheme.Modules.pullbackCongr hpi).hom.app N ≫
        (Scheme.Modules.pullbackId X).hom.app N)))) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (eq_whisker
    (ProjTwistTheta.restrictUnit_comp_map_restrictFunctorIsoPullback ι N) _) ?_
  refine Eq.trans (eq_whisker htid.symm _) ?_
  exact transpose_twistTail p ι hpi N

/-- On sections over `W`, restriction followed by `twistTrivialisation` is the isomorphism `N ≅ (p ≫
ι)_* N`. -/
theorem twistTrivialisation_app_preimage (W : X.Opens) :
    N.presheaf.map (homOfLE (ι.image_preimage_le W)).op ≫
        (twistTrivialisation p ι hpi N).app (ι ⁻¹ᵁ W) =
      ((Scheme.Modules.pushforwardCongr hpi).inv.app N).app W := by
  have h := congrArg
    (fun φ : N ⟶ (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pushforward p).obj N) ↦
      Scheme.Modules.Hom.app φ W)
    (restrictUnit_comp_map_twistTrivialisation p ι hpi N)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.pushforward_map_app] at h
  exact h

end Trivialisation

end Twist

/-! ### The morphism of the twists for a homomorphism of graded rings -/

section TwistAdjoint

universe w w'

variable {R₁ R₂ : Type u} {σ : Type w} {τ : Type w'}
  [CommRing R₁] [CommRing R₂] [SetLike σ R₁] [AddSubgroupClass σ R₁]
  [SetLike τ R₂] [AddSubgroupClass τ R₂]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- For a homomorphism `ψ` of graded rings, `twistTranspose` of the morphism of the twists [Stacks,
Tag 01MY] is the composite of `twistPushforwardMap` and `twistTrivialisation`. -/
theorem twistTranspose_eq (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (p : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ ψ).toScheme)
    (g : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : p ≫ mapHom 𝒜 ℬ ψ = g)
    (hpi : p ≫ (mapDomain 𝒜 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ)) :
    twistTranspose p (mapHom 𝒜 ℬ ψ) (mapDomain 𝒜 ℬ ψ).ι g hg hpi
        (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) (twistMap 𝒜 ℬ ψ n) =
      legComposite p (mapHom 𝒜 ℬ ψ) g hg (twistingSheaf 𝒜 n)
        ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n))
        (twistingSheaf ℬ n) (twistPushforwardMap 𝒜 ℬ ψ n)
        (twistTrivialisation p (mapDomain 𝒜 ℬ ψ).ι hpi (twistingSheaf ℬ n)) := by
  refine Eq.trans (congrArg (fun z ↦ legComposite p (mapHom 𝒜 ℬ ψ) g hg (twistingSheaf 𝒜 n)
      ((Scheme.Modules.pullback (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n)) (twistingSheaf ℬ n)
      z (transpose p ((Scheme.Modules.pullback (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n))
        ((Scheme.Modules.pullbackComp p (mapDomain 𝒜 ℬ ψ).ι).hom.app (twistingSheaf ℬ n) ≫
          (Scheme.Modules.pullbackCongr hpi).hom.app (twistingSheaf ℬ n) ≫
          (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj ℬ)).hom.app (twistingSheaf ℬ n))))
      (unit_comp_map_twistMap 𝒜 ℬ ψ n)) ?_
  exact legComposite_comp_map p (mapHom 𝒜 ℬ ψ) g hg (twistingSheaf 𝒜 n)
    ((Scheme.Modules.pullback (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n)) (twistingSheaf ℬ n)
    ((Scheme.Modules.restrictFunctor (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n))
    (twistPushforwardMap 𝒜 ℬ ψ n)
    ((Scheme.Modules.restrictFunctorIsoPullback (mapDomain 𝒜 ℬ ψ).ι).hom.app (twistingSheaf ℬ n))
    (transpose p ((Scheme.Modules.pullback (mapDomain 𝒜 ℬ ψ).ι).obj (twistingSheaf ℬ n))
      ((Scheme.Modules.pullbackComp p (mapDomain 𝒜 ℬ ψ).ι).hom.app (twistingSheaf ℬ n) ≫
        (Scheme.Modules.pullbackCongr hpi).hom.app (twistingSheaf ℬ n) ≫
        (Scheme.Modules.pullbackId (AlgebraicGeometry.Proj ℬ)).hom.app (twistingSheaf ℬ n)))

end TwistAdjoint

/-! ### The relative `Proj` -/

section Instance

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U V : S.Opens) (hUV : U ≤ V)
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (n : ℤ)

/-- For affine opens `U ⊆ V`, the adjoint of the isomorphism of the pullback of `𝒪(n)` with `𝒪(n)`
on `Proj A(U)` is `twistTranspose` of the morphism of the twists for the restriction map `A(V) ⟶
A(U)`. -/
theorem transpose_projInclusionTwistIso :
    transpose (projInclusionMap A U V hUV hU hV) (twistingSheaf (A.grading V) n)
        (ProjInclusionTwist.projInclusionTwistIso A U V hUV hU hV n).hom =
      twistTranspose (projInclusionTopSection A U V hUV hU hV)
        (projMapData (A.grading V) (A.grading U) (A.res hUV)).hom
        (mapDomain (A.grading V) (A.grading U) (A.res hUV)).ι
        (projInclusionMap A U V hUV hU hV) (projInclusionMap_eq_comp A U V hUV hU hV)
        (projInclusionTopSection_ι A U V hUV hU hV)
        (twistingSheaf (A.grading V) n) (twistingSheaf (A.grading U) n)
        ((projMapData (A.grading V) (A.grading U) (A.res hUV)).twistMap n) :=
  Eq.trans
    (congrArg (fun w ↦ transpose (projInclusionMap A U V hUV hU hV)
        (twistingSheaf (A.grading V) n) w)
      ((ProjInclusionTwist.projInclusionTwistIso_hom A U V hUV hU hV n).trans
        (ProjInclusionTwist.projInclusionTwistMap_eq A U V hUV hU hV n)))
    (transpose_sixFold (projInclusionTopSection A U V hUV hU hV)
      (projMapData (A.grading V) (A.grading U) (A.res hUV)).hom
      (mapDomain (A.grading V) (A.grading U) (A.res hUV)).ι
      (projInclusionMap A U V hUV hU hV) (projInclusionMap_eq_comp A U V hUV hU hV)
      (projInclusionTopSection_ι A U V hUV hU hV)
      (twistingSheaf (A.grading V) n) (twistingSheaf (A.grading U) n)
      ((projMapData (A.grading V) (A.grading U) (A.res hUV)).twistMap n))

end Instance

/-! ### The cocycle condition -/

/-- Morphisms `a : β^* M ⟶ P`, `b : α^* P ⟶ N` and `c : γ^* M ⟶ N` satisfy the cocycle condition if
their adjoints do. -/
theorem cocycle_of_legComposite {X Z Y : Scheme.{u}} (α : X ⟶ Z) (β : Z ⟶ Y) (γ : X ⟶ Y)
    (hγ : α ≫ β = γ) {M : Y.Modules} {P : Z.Modules} {N : X.Modules}
    {a : (Scheme.Modules.pullback β).obj M ⟶ P} {b : (Scheme.Modules.pullback α).obj P ⟶ N}
    {c : (Scheme.Modules.pullback γ).obj M ⟶ N}
    {a' : M ⟶ (Scheme.Modules.pushforward β).obj P} {b' : P ⟶ (Scheme.Modules.pushforward α).obj N}
    {c' : M ⟶ (Scheme.Modules.pushforward γ).obj N}
    (ha : transpose β M a = a') (hb : transpose α P b = b') (hc : transpose γ M c = c')
    (h : legComposite α β γ hγ M P N a' b' = c') :
    (Scheme.Modules.pullbackCongr hγ).inv.app M ≫
        (Scheme.Modules.pullbackComp α β).inv.app M ≫
        (Scheme.Modules.pullback α).map a ≫ b = c := by
  subst ha hb hc
  exact hom_ext_of_transpose (Scheme.Modules.pullbackPushforwardAdjunction γ)
    ((transpose_legComp α β γ hγ M P N a b).trans
      ((legTranspose_eq_legComposite α β γ hγ M P N a b).trans h))

section Cocycle

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (n : ℤ) (W W' U : S.Opens)
  (hWW' : W ≤ W') (hW'U : W' ≤ U) (hWU : W ≤ U) (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hU : IsAffineOpen U)

/-- If the adjoints of the isomorphisms of the twists for affine opens `W ⊆ W' ⊆ U` satisfy the
cocycle condition, so do the isomorphisms. -/
theorem isCocycle_of_transpose
    (htr : legComposite (projInclusionMap A W W' hWW' hW hW')
        (projInclusionMap A W' U hW'U hW' hU) (projInclusionMap A W U hWU hW hU)
        (RelativeProjTwistGlue.projInclusionMap_comp A W W' U hWW' hW'U hW hW' hU)
        (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading W') n)
        (twistingSheaf (A.grading W) n)
        (twistTranspose (projInclusionTopSection A W' U hW'U hW' hU)
          (projMapData (A.grading U) (A.grading W') (A.res hW'U)).hom
          (mapDomain (A.grading U) (A.grading W') (A.res hW'U)).ι
          (projInclusionMap A W' U hW'U hW' hU)
          (projInclusionMap_eq_comp A W' U hW'U hW' hU)
          (projInclusionTopSection_ι A W' U hW'U hW' hU)
          (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading W') n)
          ((projMapData (A.grading U) (A.grading W') (A.res hW'U)).twistMap n))
        (twistTranspose (projInclusionTopSection A W W' hWW' hW hW')
          (projMapData (A.grading W') (A.grading W) (A.res hWW')).hom
          (mapDomain (A.grading W') (A.grading W) (A.res hWW')).ι
          (projInclusionMap A W W' hWW' hW hW')
          (projInclusionMap_eq_comp A W W' hWW' hW hW')
          (projInclusionTopSection_ι A W W' hWW' hW hW')
          (twistingSheaf (A.grading W') n) (twistingSheaf (A.grading W) n)
          ((projMapData (A.grading W') (A.grading W) (A.res hWW')).twistMap n)) =
      twistTranspose (projInclusionTopSection A W U hWU hW hU)
        (projMapData (A.grading U) (A.grading W) (A.res hWU)).hom
        (mapDomain (A.grading U) (A.grading W) (A.res hWU)).ι
        (projInclusionMap A W U hWU hW hU) (projInclusionMap_eq_comp A W U hWU hW hU)
        (projInclusionTopSection_ι A W U hWU hW hU)
        (twistingSheaf (A.grading U) n) (twistingSheaf (A.grading W) n)
        ((projMapData (A.grading U) (A.grading W) (A.res hWU)).twistMap n)) :
    (Scheme.Modules.pullbackCongr
            (RelativeProjTwistGlue.projInclusionMap_comp
              A W W' U hWW' hW'U hW hW' hU)).inv.app
          (twistingSheaf (A.grading U) n) ≫
        (Scheme.Modules.pullbackComp (projInclusionMap A W W' hWW' hW hW')
            (projInclusionMap A W' U hW'U hW' hU)).inv.app
          (twistingSheaf (A.grading U) n) ≫
        (Scheme.Modules.pullback (projInclusionMap A W W' hWW' hW hW')).map
          (ProjInclusionTwist.projInclusionTwistIso A W' U hW'U hW' hU n).hom ≫
        (ProjInclusionTwist.projInclusionTwistIso A W W' hWW' hW hW' n).hom =
      (ProjInclusionTwist.projInclusionTwistIso A W U hWU hW hU n).hom :=
  cocycle_of_legComposite _ _ _ _ (transpose_projInclusionTwistIso A W' U hW'U hW' hU n)
    (transpose_projInclusionTwistIso A W W' hWW' hW hW' n)
    (transpose_projInclusionTwistIso A W U hWU hW hU n) htr

end Cocycle

end DCAG.AlgebraicGeometry.ProjTwistCocycle

end
