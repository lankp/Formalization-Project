/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ElementaryDistinguishedSquareGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Etale
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.EtaleFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# Pushouts of open subspaces along separated étale morphisms

## Main results

* `AlgebraicGeometry.Space.exists_pushout_isElementaryDistinguishedSquare`: an open subspace `V'` of
  an algebraic space `V` and a separated étale morphism `V' ⟶ U` have a pushout `W`, and `(U ⊆ W, V
  ⟶ W)` is an elementary distinguished square
* `AlgebraicGeometry.Space.isPullback_of_isPushout_of_isEtale_of_isSeparated`: this pushout square
  is cartesian

## References

* [Stacks Project, Tag 0DVJ](https://stacks.math.columbia.edu/tag/0DVJ)
* [Stacks Project, Tag 04S6](https://stacks.math.columbia.edu/tag/04S6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Extensive and adhesive categories -/

section Generic

variable {C : Type u} [Category.{v} C]

/-- In an extensive category the base change of `X₁ ⨿ X₂ ⟶ Q` along `y : Y ⟶ Q` is the coproduct of
the base changes of `X₁` and `X₂`. -/
private theorem isPullback_coprod [HasPullbacks C] [FinitaryExtensive C] {A₁ A₂ X₁ X₂ Y Q : C}
    {a₁ : A₁ ⟶ X₁} {b₁ : A₁ ⟶ Y} {x₁ : X₁ ⟶ Q} {a₂ : A₂ ⟶ X₂} {b₂ : A₂ ⟶ Y} {x₂ : X₂ ⟶ Q}
    {y : Y ⟶ Q}
    (h₁ : IsPullback a₁ b₁ x₁ y) (h₂ : IsPullback a₂ b₂ x₂ y) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc x₁ x₂) y := by
  let b : ∀ k, pairFunction A₁ A₂ k ⟶ Y := fun k ↦ WalkingPair.casesOn k b₁ b₂
  let a : ∀ k, pairFunction A₁ A₂ k ⟶ pairFunction X₁ X₂ k := fun k ↦ WalkingPair.casesOn k a₁ a₂
  let c : Cofan (pairFunction X₁ X₂) := BinaryCofan.mk coprod.inl coprod.inr
  have h := IsUniversalColimit.isPullback_of_isColimit_left (a := c)
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod X₁ X₂)).isUniversal
    (fun k ↦ WalkingPair.casesOn k x₁ x₂) (coprod.desc x₁ x₂) y b a
    (by rintro (_ | _); exacts [h₁.flip, h₂.flip]) (coprodIsCoprod A₁ A₂)
    (by rintro (_ | _); exacts [coprod.inl_desc _ _, coprod.inr_desc _ _])
  have hdesc (Z : C) (f : ∀ k, pairFunction A₁ A₂ k ⟶ Z) :
      Cofan.IsColimit.desc (coprodIsCoprod A₁ A₂) f = coprod.desc (f .left) (f .right) :=
    Cofan.IsColimit.hom_ext (coprodIsCoprod A₁ A₂) _ _ fun k ↦ by
      cases k
      · exact (Cofan.IsColimit.fac (coprodIsCoprod A₁ A₂) f .left).trans (coprod.inl_desc _ _).symm
      · exact (Cofan.IsColimit.fac (coprodIsCoprod A₁ A₂) f .right).trans (coprod.inr_desc _ _).symm
  have hb : Cofan.IsColimit.desc (coprodIsCoprod A₁ A₂) b = coprod.desc b₁ b₂ := hdesc _ b
  have hm : coprod.map a₁ a₂ = coprod.desc (a₁ ≫ coprod.inl) (a₂ ≫ coprod.inr) := by
    apply coprod.hom_ext <;> simp
  have ha : Cofan.IsColimit.desc (coprodIsCoprod A₁ A₂) (fun k ↦ a k ≫ c.inj k) =
      (coprod.map a₁ a₂ : A₁ ⨿ A₂ ⟶ c.pt) := (hdesc _ _).trans hm.symm
  exact (h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (hb.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (ha.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).flip

/-- Let `j : U ⟶ Q` be a monomorphism and `f : V ⟶ Q` a morphism in an extensive category.  The
kernel pair of `U ⨿ V ⟶ Q` is the coproduct of `U`, two copies of `U ×_Q V`, and `V ×_Q V`. -/
private theorem isPullback_coprod_desc_self [HasPullbacks C] [FinitaryExtensive C] {A R U V Q : C}
    {j : U ⟶ Q} [Mono j] {f : V ⟶ Q} {i : A ⟶ V} {g : A ⟶ U} (h : IsPullback i g f j)
    {v₁ v₂ : R ⟶ V} (hv : IsPullback v₁ v₂ f f) :
    IsPullback (coprod.map (coprod.desc (𝟙 U) g) (coprod.desc i v₂))
      (coprod.desc (coprod.map (𝟙 U) i) (coprod.map g v₁)) (coprod.desc j f) (coprod.desc j f) :=
  isPullback_coprod (isPullback_coprod (IsKernelPair.id_of_mono j) h).flip
    (isPullback_coprod h.flip hv).flip

attribute [local simp] coprod.inl_desc coprod.inr_desc

/-- Collapsing the summand `D` of `A ⨿ D` onto `A` and then pushing along `i : A ⟶ V` is the
same as pushing `A ⨿ D` into `V ⨿ D` and then collapsing. -/
private theorem isPushout_coprod_map_desc [HasBinaryCoproducts C]
    {A V D : C} (i : A ⟶ V) (a : D ⟶ A) :
    IsPushout (coprod.map i (𝟙 D)) (coprod.desc (𝟙 A) a)
      (coprod.desc (𝟙 V) (a ≫ i)) i := by
  have hw : coprod.map i (𝟙 D) ≫ coprod.desc (𝟙 V) (a ≫ i) =
      coprod.desc (𝟙 A) a ≫ i := by
    apply coprod.hom_ext <;> simp
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ coprod.inl ≫ s.inl) ?_ ?_ ?_⟩⟩
  · intro s
    apply coprod.hom_ext
    · simp
    · have hA := congrArg (fun k ↦ (coprod.inl : A ⟶ A ⨿ D) ≫ k) s.condition
      have hD := congrArg (fun k ↦ (coprod.inr : D ⟶ A ⨿ D) ≫ k) s.condition
      simp only [coprod.inl_map_assoc, coprod.inl_desc_assoc,
        Category.id_comp] at hA
      simp only [coprod.inr_map_assoc, coprod.inr_desc_assoc,
        Category.id_comp] at hD
      simpa [Category.assoc, hA] using hD.symm
  · intro s
    simpa using congrArg (fun k ↦ (coprod.inl : A ⟶ A ⨿ D) ≫ k) s.condition
  · intro s m hm _
    simpa using congrArg (fun k ↦ (coprod.inl : V ⟶ V ⨿ D) ≫ k) hm

/-- Let the square of `i : A ⟶ V`, `g : A ⟶ U`, `f : V ⟶ W` and `j : U ⟶ W` be a pushout in an
adhesive and extensive category, with `i` a monomorphism.  If `A ⨿ D` is the kernel pair of `g`,
with `A` as the diagonal, then `V ⨿ D` is the kernel pair of `f`. -/
private theorem isPullback_coprod_kernelPair [HasPullbacks C] [FinitaryExtensive C]
    [Adhesive C] {A U V W D : C} {i : A ⟶ V} [Mono i] {g : A ⟶ U} {f : V ⟶ W} {j : U ⟶ W}
    {a b : D ⟶ A}
    (h : IsPushout i g f j)
    (hP : IsPullback (coprod.desc (𝟙 A) a) (coprod.desc (𝟙 A) b) g g) :
    IsPullback (coprod.desc (𝟙 V) (a ≫ i)) (coprod.desc (𝟙 V) (b ≫ i)) f f := by
  have hab : a ≫ g = b ≫ g := by simpa using coprod.inr ≫= hP.w
  have hw : coprod.desc (𝟙 V) (b ≫ i) ≫ f = coprod.desc (𝟙 V) (a ≫ i) ≫ f := by
    apply coprod.hom_ext
    · simp
    · simp [h.w, reassoc_of% hab]
  have hi : IsPullback (coprod.map i (𝟙 D)) (coprod.desc (𝟙 A) a) (coprod.desc (𝟙 V) (a ≫ i)) i :=
    isPullback_coprod (IsPullback.id_vert i) (IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (Category.id_comp _) (fun s ↦ s.fst) (fun _ ↦ Category.comp_id _)
      (fun s ↦ (cancel_mono i).1 (by rw [Category.assoc]; exact s.condition))
      fun s m hm _ ↦ by simpa using hm))
  have htop := isPushout_coprod_map_desc i b
  exact (((Adhesive.van_kampen h) (coprod.map i (𝟙 D)) (coprod.desc (𝟙 A) b)
    (coprod.desc (𝟙 V) (b ≫ i)) i (coprod.desc (𝟙 A) a) (coprod.desc (𝟙 V) (a ≫ i)) g f
    hi hP.flip ⟨hw⟩ h.toCommSq htop.toCommSq).mp htop).1.flip

/-- For a pushout `W` of `i : A ⟶ V` and `g : A ⟶ U` the morphism `U ⨿ V ⟶ W` is an epimorphism. -/
private theorem epi_coprod_desc_of_isPushout [HasBinaryCoproducts C] {A U V W : C} {i : A ⟶ V}
    {g : A ⟶ U} {f : V ⟶ W} {j : U ⟶ W} (h : IsPushout i g f j) : Epi (coprod.desc j f) :=
  ⟨fun _ _ hab ↦ h.hom_ext (by simpa only [coprod.inr_desc_assoc] using coprod.inr ≫= hab)
    (by simpa only [coprod.inl_desc_assoc] using coprod.inl ≫= hab)⟩

/-- Two morphisms whose images under a fully faithful functor are a kernel pair form an equivalence
relation. -/
private def equivalenceRelationOfIsKernelPairMap {D : Type*} [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful]
    {R X : C} (s t : R ⟶ X) [HasPullback t s]
    {Y : D} (q : F.obj X ⟶ Y)
    (h : IsKernelPair q (F.map s) (F.map t)) : EquivalenceRelation s t := by
  have hw : F.map (pullback.fst t s ≫ s) ≫ q =
      F.map (pullback.snd t s ≫ t) ≫ q := by
    simp only [Functor.map_comp, Category.assoc]
    rw [h.w, ← Category.assoc, ← F.map_comp, pullback.condition,
      F.map_comp, Category.assoc, ← h.w]
  refine
    { right_cancellation := ?_
      r := F.preimage (h.lift (𝟙 _) (𝟙 _) (by simp))
      s := F.preimage (h.lift (F.map t) (F.map s) h.w.symm)
      c := pullback.cone t s
      isLimit := pullback.isLimit t s
      t := F.preimage (h.lift (F.map (pullback.fst t s ≫ s))
        (F.map (pullback.snd t s ≫ t)) hw)
      reflexivity₁ := ?_
      reflexivity₂ := ?_
      symmetry₁ := ?_
      symmetry₂ := ?_
      transitivity₁ := ?_
      transitivity₂ := ?_ }
  · intro Z a b ha hb
    apply F.map_injective
    exact h.hom_ext (by simp only [← F.map_comp, ha])
      (by simp only [← F.map_comp, hb])
  all_goals
    apply F.map_injective
    simp only [Functor.map_comp, Functor.map_preimage,
      IsKernelPair.lift_fst, IsKernelPair.lift_snd, pullback.cone,
      PullbackCone.fst_limit_cone, PullbackCone.snd_limit_cone]
  all_goals exact (F.map_id X).symm

/-- Let `V ⟶ W` and `U ⟶ W` be a pushout of a monomorphism `A ⟶ V` in an adhesive and extensive
category, and `Z ⟶ W` a morphism.  If `U ×_W Z` is initial, then `V ×_W Z ⟶ Z` is an isomorphism. -/
private theorem isIso_pullback_of_initial_other_leg [Adhesive C] [HasPullbacks C]
    [FinitaryExtensive C] {A U V W Z P T : C}
    (i : A ⟶ V) [Mono i] (g : A ⟶ U) (f : V ⟶ W) (j : U ⟶ W)
    (h : IsPushout i g f j) (z : Z ⟶ W)
    (p : P ⟶ Z) (a : P ⟶ V) (r : T ⟶ Z) (b : T ⟶ U)
    (hp : IsPullback p a z f) (hr : IsPullback r b z j) (hT : IsInitial T) :
    IsIso p := by
  obtain ⟨A', i', g', a', _, _, htop⟩ :=
    ((IsPushout.isVanKampen_iff'.mp (Adhesive.van_kampen h)) p r a b z
      hp.toCommSq hr.toCommSq).mp ⟨hp, hr⟩
  exact htop.isIso_inl_of_isIso (hT.isIso_to g')

end Generic

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Coproducts of algebraic spaces -/

/-- For a separated morphism `f : X ⟶ Y` of algebraic spaces, the complement of the diagonal of `X
×_Y X` is an open subspace. -/
private theorem exists_offDiagonal {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsSeparated B S hS f.hom) :
    ∃ (D : AlgebraicSpaces B S hS) (d : D ⟶ AlgebraicSpaces.fiberProduct B S hS f f),
      IsOpenImmersion B S hS d.hom ∧ Set.range (pointsMap B S hS D.obj d.hom) =
        (Set.range (pointsMap B S hS X.obj (pullback.diagonal f.hom)))ᶜ := by
  have hP := (AlgebraicSpaces.fiberProduct B S hS f f).2
  have hc : IsClosed (Set.range (pointsMap B S hS X.obj (pullback.diagonal f.hom))) :=
    isClosed_range_pointsMap_of_isClosedImmersion B S hS hP _ hf
  let O := (openSubspacesOrderIso B S hS _ hP).symm ⟨_, hc.isOpen_compl⟩
  refine ⟨⟨O.1.toFunctor, O.2.1⟩, ObjectProperty.homMk O.1.ι, O.2.2, ?_⟩
  change Set.range (pointsMap B S hS _ O.1.ι) = _
  rw [← openSubspacesOrderIso_apply B S hS _ hP O, OrderIso.apply_symm_apply]

/-- Two morphisms from an algebraic space without points agree. -/
private theorem hom_ext_of_isEmpty_points
    {X Y : AlgebraicSpaces B S hS} (hX : IsEmpty (points B S hS X.obj)) (f g : X ⟶ Y) :
    f = g := by
  let A : Empty → AlgebraicSpaces B S hS := Empty.elim
  let i : ∀ a, A a ⟶ X := fun a ↦ a.elim
  have hc : IsEtaleCovering B S hS (fun a ↦ (A a).obj) (fun a ↦ (i a).hom) := by
    refine ⟨X.property, (fun a ↦ a.elim), (fun a ↦ a.elim), ?_⟩
    ext x
    exact (hX.false x).elim
  have hcov := isFpqcCovering_of_isEtaleCovering B S hS _ _ hc
  obtain ⟨d, _, hd⟩ := existsUnique_desc_of_fpqcCovering B S hS i hcov Y
    (fun a ↦ a.elim) (fun a ↦ a.elim)
  exact (hd f (fun a ↦ a.elim)).trans (hd g (fun a ↦ a.elim)).symm

/-- Monomorphisms which form an étale covering of an algebraic space `Y` and have pairwise disjoint
images make `Y` the coproduct of their sources. -/
private def isColimitOfDisjointEtaleCovering
    {I : Type v} {X : I → AlgebraicSpaces B S hS} {Y : AlgebraicSpaces B S hS}
    (f : ∀ i, X i ⟶ Y) (hm : ∀ i, Mono (f i).hom)
    (hc : IsEtaleCovering B S hS (fun i ↦ (X i).obj) (fun i ↦ (f i).hom))
    (hd : Pairwise fun i j ↦ Disjoint
      (Set.range (pointsMap B S hS (X i).obj (f i).hom))
      (Set.range (pointsMap B S hS (X j).obj (f j).hom))) :
    IsColimit (Cofan.mk Y f) := by
  classical
  have hcov := isFpqcCovering_of_isEtaleCovering B S hS _ _ hc
  have hdesc (s : Cofan X) : ∃! k : Y ⟶ s.pt, ∀ i, f i ≫ k = s.inj i := by
    apply existsUnique_desc_of_fpqcCovering B S hS f hcov s.pt s.inj
    intro i j
    by_cases hij : i = j
    · subst j
      apply ObjectProperty.hom_ext
      have hmi : Mono (f i).hom := hm i
      have hp : pullback.fst (f i).hom (f i).hom = pullback.snd (f i).hom (f i).hom :=
        (cancel_mono (f i).hom).mp pullback.condition
      change pullback.fst (f i).hom (f i).hom ≫ _ = pullback.snd (f i).hom (f i).hom ≫ _
      rw [hp]
    · apply hom_ext_of_isEmpty_points B S hS
      refine ⟨fun x ↦ ?_⟩
      have hp := congrArg (fun k ↦ pointsMap B S hS (pullback (f i).hom (f j).hom) k x)
          (pullback.condition (f := (f i).hom) (g := (f j).hom))
      have e₁ := pointsMap_comp_apply B S hS (pullback.fst (f i).hom (f j).hom) (f i).hom x
      have e₂ := pointsMap_comp_apply B S hS (pullback.snd (f i).hom (f j).hom) (f j).hom x
      exact Set.disjoint_left.mp (hd hij) ⟨_, rfl⟩ ⟨_, e₂.symm.trans (hp.symm.trans e₁)⟩
  exact Cofan.IsColimit.mk _ (fun s ↦ (hdesc s).choose)
    (fun s i ↦ (hdesc s).choose_spec.1 i)
    (fun s m hm ↦ (hdesc s).choose_spec.2 m hm)

/-- A finite coproduct of algebraic spaces is a coproduct of the underlying sheaves. -/
private def isColimitSheafOfFinite {I : Type v} [Finite I] {X : I → AlgebraicSpaces B S hS}
    {Y : AlgebraicSpaces B S hS} (f : ∀ i, X i ⟶ Y) (hf : IsColimit (Cofan.mk Y f)) :
    IsColimit (Cofan.mk ((algebraicSpacesToSheaf B S hS).obj Y)
      (fun i ↦ (algebraicSpacesToSheaf B S hS).map (f i))) := by
  classical
  let E := algebraicSpacesToSheaf B S hS
  let hG := coproductIsCoproduct fun i ↦ E.obj (X i)
  let W : AlgebraicSpaces B S hS :=
    ⟨_, isAlgebraicSpace_finiteCoproduct B S hS _ (fun i ↦ (X i).2) _ _ hG⟩
  let ι (i : I) : X i ⟶ W := ObjectProperty.homMk (Sigma.ι (fun i ↦ E.obj (X i)) i).hom
  have hW : IsColimit (Cofan.mk W ι) := isColimitOfIsColimitCofanMkObj E _ _ hG
  let e := hW.coconePointUniqueUpToIso hf
  exact hG.ofIsoColimit (Cocone.ext (E.mapIso e) fun i ↦
    (E.map_comp (ι i.as) e.hom).symm.trans
      (congrArg E.map (hW.comp_coconePointUniqueUpToIso_hom hf i)))

/-- An algebraic space without points is initial among the sheaves of sets. -/
private def isInitialSheafOfIsEmptyPoints (X : AlgebraicSpaces B S hS)
    (hX : IsEmpty (points B S hS X.obj)) : IsInitial ((algebraicSpacesToSheaf B S hS).obj X) :=
  let A : Empty → AlgebraicSpaces B S hS := Empty.elim
  let i : ∀ a, A a ⟶ X := fun a ↦ a.elim
  (isColimitEquivIsInitialOfIsEmpty _ _).toFun
    (isColimitSheafOfFinite B S hS i (isColimitOfDisjointEtaleCovering B S hS i (fun a ↦ a.elim)
      ⟨X.property, fun a ↦ a.elim, fun a ↦ a.elim, Set.eq_univ_of_forall fun x ↦ (hX.false x).elim⟩
      fun a ↦ a.elim))

/-- Let `a : A ⟶ P` and `d : D ⟶ P` be open immersions of algebraic spaces whose images are
complementary sets of points.  Then `P` is the coproduct of `A` and `D` among the sheaves of sets.
-/
private def isColimitBinaryCofanOfCompl {A D P : AlgebraicSpaces B S hS} (a : A ⟶ P) (d : D ⟶ P)
    (ha : IsOpenImmersion B S hS a.hom) (hd : IsOpenImmersion B S hS d.hom)
    (h : Set.range (pointsMap B S hS D.obj d.hom) = (Set.range (pointsMap B S hS A.obj a.hom))ᶜ) :
    IsColimit (BinaryCofan.mk ((algebraicSpacesToSheaf B S hS).map a)
      ((algebraicSpacesToSheaf B S hS).map d)) := by
  let f : ∀ i, pairFunction A D i ⟶ P := fun i ↦ WalkingPair.casesOn i a d
  have hc : IsEtaleCovering B S hS (fun i ↦ (pairFunction A D i).obj) (fun i ↦ (f i).hom) := by
    refine ⟨P.2, fun i ↦ (pairFunction A D i).2, ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
    · rintro (_ | _)
      exacts [isEtale_of_isOpenImmersion B S hS ha, isEtale_of_isOpenImmersion B S hS hd]
    · by_cases hx : x ∈ Set.range (pointsMap B S hS A.obj a.hom)
      · exact Set.mem_iUnion.2 ⟨WalkingPair.left, hx⟩
      · exact Set.mem_iUnion.2 ⟨WalkingPair.right, h.symm ▸ hx⟩
  refine (IsColimit.equivOfNatIsoOfIso (diagramIsoPair _) _ _ ?_).toFun
    (isColimitSheafOfFinite B S hS f
    (isColimitOfDisjointEtaleCovering B S hS f ?_ hc ?_))
  · refine Cocone.ext (Iso.refl _) ?_
    rintro ⟨_ | _⟩ <;> simp [f]
  · rintro (_ | _)
    exacts [mono_of_isOpenImmersion B S hS _ ha, mono_of_isOpenImmersion B S hS _ hd]
  · rintro (_ | _) (_ | _) hij
    exacts [(hij rfl).elim, h ▸ disjoint_compl_right, h ▸ disjoint_compl_left, (hij rfl).elim]

/-- The coproduct of two algebraic spaces among the sheaves of sets is an algebraic space. -/
private theorem isAlgebraicSpace_coprod {F G : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (hF : IsAlgebraicSpace B S hS F.obj) (hG : IsAlgebraicSpace B S hS G.obj) :
    IsAlgebraicSpace B S hS (F ⨿ G).obj :=
  isAlgebraicSpace_finiteCoproduct B S hS (fun k ↦ (pairFunction F G k).obj)
    (fun k ↦ WalkingPair.casesOn k hF hG) (F ⨿ G)
    (fun k ↦ (BinaryCofan.mk coprod.inl coprod.inr).ι.app ⟨k⟩) (coprodIsCoprod F G)

/-- The summands of a coproduct of algebraic spaces form an étale covering. -/
private theorem isEtaleCovering_of_isColimit {I : Type u}
    {A : I → Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {X : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (hA : ∀ i, IsAlgebraicSpace B S hS (A i).obj) (hX : IsAlgebraicSpace B S hS X.obj)
    (ι : ∀ i, A i ⟶ X) (hc : IsColimit (Cofan.mk X ι)) :
    IsEtaleCovering B S hS (fun i ↦ (A i).obj) (fun i ↦ (ι i).hom) := by
  have hι := coproductIncl_isOpenImmersion B S hS A X ι hc
  let O : I → Subfunctor X.obj := fun i ↦ Subfunctor.range (ι i).hom
  have ho (i : I) : IsOpenSubspace B S hS (O i) :=
    isOpenSubspace_subfunctorRange B S hS (hA i) (hι i)
  let k : (∐ fun i ↦ (A i).obj) ⟶ (∐ fun i ↦ (O i).toFunctor) :=
    Sigma.desc fun i ↦ Subfunctor.toRange (ι i).hom ≫ Sigma.ι (fun i ↦ (O i).toFunctor) i
  have hfac : k ≫ Sigma.desc (fun i ↦ (O i).ι) = Sigma.desc (fun i ↦ (ι i).hom) :=
    Sigma.hom_ext _ _ fun i ↦ by simp [k, O, Subfunctor.toRange_ι]
  have := coproduct_locallySurjective (BigFppfOver.topology B S hS) A ι hc
  have hp := (isZariskiCover_iff_iUnion_points B S hS X.obj hX I O ho).1
    ⟨ho, Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ hfac⟩
  refine ⟨hX, hA, fun i ↦ isEtale_of_isOpenImmersion B S hS (hι i), ?_⟩
  rw [← hp]
  refine Set.iUnion_congr fun i ↦ ?_
  have : Mono (ι i).hom := mono_of_isOpenImmersion B S hS _ (hι i)
  rw [← Subfunctor.toRange_ι (ι i).hom, pointsMap_comp,
    (pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange (ι i).hom)).range_comp]

/-- A morphism from a coproduct of two algebraic spaces is étale if its restrictions to the summands
are. -/
private theorem isEtale_coprod_desc {A D Y : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (hA : IsAlgebraicSpace B S hS A.obj) (hD : IsAlgebraicSpace B S hS D.obj)
    (hY : IsAlgebraicSpace B S hS Y.obj) {f : A ⟶ Y} {g : D ⟶ Y} (hf : IsEtale B S hS f.hom)
    (hg : IsEtale B S hS g.hom) : IsEtale B S hS (coprod.desc f g).hom := by
  let e : ULift.{u} WalkingPair ≃ WalkingPair := Equiv.ulift
  let ι (k : WalkingPair) : pairFunction A D k ⟶ A ⨿ D :=
    (BinaryCofan.mk coprod.inl coprod.inr).ι.app ⟨k⟩
  have hc : IsColimit (Cofan.mk (A ⨿ D) fun k ↦ ι (e k)) :=
    (Cofan.isColimitEquivOfEquiv e (Cofan.mk (A ⨿ D) ι)).toFun (coprodIsCoprod A D)
  have hX := isAlgebraicSpace_coprod B S hS hA hD
  have hP (k) : IsAlgebraicSpace B S hS (pairFunction A D (e k)).obj :=
    WalkingPair.casesOn (motive := fun k ↦ IsAlgebraicSpace B S hS (pairFunction A D k).obj)
      (e k) hA hD
  let Q : MorphismProperty (AlgebraicSpaces B S hS) := fun _ _ k ↦ IsEtale B S hS k.hom
  have : Q.IsLocalAtSource (Topology.precoverage.{u, u} .etale B S hS) :=
    isEtale_isLocalAtSource_etale.{u, u} B S hS
  let Xs : AlgebraicSpaces B S hS := ⟨_, hX⟩
  let ιs (k) : (⟨_, hP k⟩ : AlgebraicSpaces B S hS) ⟶ Xs := ObjectProperty.homMk (ι (e k)).hom
  have hR : Presieve.ofArrows _ ιs ∈ Topology.precoverage.{u, u} .etale B S hS Xs :=
    ⟨_, _, ιs, rfl, hX, hP, isEtaleCovering_of_isColimit B S hS hP hX _ hc⟩
  change Q (ObjectProperty.homMk (coprod.desc f g).hom : Xs ⟶ ⟨Y.obj, hY⟩)
  refine MorphismProperty.IsLocalAtSource.of_forall_comp (P := Q) hR ?_
  rintro T _ ⟨⟨_ | _⟩⟩
  · change IsEtale B S hS (coprod.inl ≫ coprod.desc f g).hom
    rwa [coprod.inl_desc]
  · change IsEtale B S hS (coprod.inr ≫ coprod.desc f g).hom
    rwa [coprod.inr_desc]

/-- A coproduct of two étale morphisms of algebraic spaces is étale. -/
private theorem isEtale_coprod_map {A D X Y : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (hA : IsAlgebraicSpace B S hS A.obj) (hD : IsAlgebraicSpace B S hS D.obj)
    (hX : IsAlgebraicSpace B S hS X.obj) (hY : IsAlgebraicSpace B S hS Y.obj) {f : A ⟶ X}
    {g : D ⟶ Y}
    (hf : IsEtale B S hS f.hom) (hg : IsEtale B S hS g.hom) :
    IsEtale B S hS (coprod.map f g).hom := by
  have hι := coproductIncl_isOpenImmersion B S hS (pairFunction X Y) (X ⨿ Y)
    (fun k ↦ (BinaryCofan.mk coprod.inl coprod.inr).ι.app ⟨k⟩) (coprodIsCoprod X Y)
  have h : coprod.map f g = coprod.desc (f ≫ coprod.inl) (g ≫ coprod.inr) := by
    apply coprod.hom_ext <;> simp
  rw [h]
  exact isEtale_coprod_desc B S hS hA hD (isAlgebraicSpace_coprod B S hS hX hY)
    (isEtale_comp B S hS hf (isEtale_of_isOpenImmersion B S hS (hι .left)))
    (isEtale_comp B S hS hg (isEtale_of_isOpenImmersion B S hS (hι .right)))

/-- Étaleness of morphisms of algebraic spaces is stable under base change among the sheaves of
sets. -/
private theorem isEtale_snd_of_isPullback {A X Y Z : AlgebraicSpaces B S hS} {a : A ⟶ X} {b : A ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) (hf : IsEtale B S hS f.hom) :
    IsEtale B S hS b.hom :=
  isEtale_of_isPullback B S hS a b f g h hf

/-! ### The quotient of an étale equivalence relation of algebraic spaces -/

/-- The quotient sheaf of an étale equivalence relation of algebraic spaces is an algebraic space,
and the quotient map is flat and locally of finite presentation. -/
private theorem isAlgebraicSpace_quotient_of_etale
    {base R X : AlgebraicSpaces B S hS} {qR : R ⟶ base} {qX : X ⟶ base}
    (r : PreRelation (Over.mk qR.hom) (Over.mk qX.hom))
    [hr : IsEquivalenceRelation r.target r.source]
    (hs : IsEtale B S hS r.source.left) (ht : IsEtale B S hS r.target.left) :
    IsAlgebraicSpace B S hS (quotientSheaf r).obj ∧
      IsFlat B S hS (toQuotientSheaf r) ∧
      IsLocallyOfFinitePresentation B S hS (toQuotientSheaf r) := by
  let G : GroupoidInAlgebraicSpaces B S hS base := groupoidOfIsEquivalenceRelation r
  have heq : groupoidPreRelation G = r := by
    refine prod.hom_ext ?_ ?_ <;>
      simp only [groupoidPreRelation, prod.lift_fst, prod.lift_snd] <;>
      exact Over.OverMorphism.ext rfl
  have hrel : IsEquivalenceRelation (groupoidPreRelation G).target
      (groupoidPreRelation G).source := heq.symm ▸ hr
  have hsG : IsFlat B S hS G.source.hom := isFlat_of_isEtale B S hS hs
  have htG : IsFlat B S hS G.target.hom := isFlat_of_isEtale B S hS ht
  have hsL : IsLocallyOfFinitePresentation B S hS G.source.hom :=
    isLocallyOfFinitePresentation_of_isEtale B S hS hs
  have htL : IsLocallyOfFinitePresentation B S hS G.target.hom :=
    isLocallyOfFinitePresentation_of_isEtale B S hS ht
  have hq : IsAlgebraicSpace B S hS (quotientSheaf (groupoidPreRelation G)).obj :=
    Space.isAlgebraicSpace_quotientSheaf (groupoidPreRelation G) G.arrows.property
      G.objects.property hrel
      (by rwa [Space.groupoidPreRelation_target_left])
      (by rwa [Space.groupoidPreRelation_target_left])
      (by rwa [Space.groupoidPreRelation_source_left])
      (by rwa [Space.groupoidPreRelation_source_left])
  exact ⟨heq ▸ hq, heq ▸ isFlat_toQuotientSheaf G hrel hq htG,
    heq ▸ isLocallyOfFinitePresentation_toQuotientSheaf G hrel hq htL⟩

/-- The quotient sheaf of a pre-relation is the coequalizer of its two projections. -/
private def isColimitQuotientSheaf
    {base R X : AlgebraicSpaces B S hS} {qR : R ⟶ base} {qX : X ⟶ base}
    (r : PreRelation (Over.mk qR.hom) (Over.mk qX.hom)) :
    IsColimit (Cofork.ofπ
      (f := (algebraicSpacesToSheaf B S hS).map (ObjectProperty.homMk r.target.left : R ⟶ X))
      (g := (algebraicSpacesToSheaf B S hS).map (ObjectProperty.homMk r.source.left : R ⟶ X))
      (⟨toQuotientSheaf r⟩ : (algebraicSpacesToSheaf B S hS).obj X ⟶ quotientSheaf r)
      (by apply Sheaf.hom_ext; exact target_comp_toQuotientSheaf r)) := by
  refine Cofork.IsColimit.mk _
    (fun c ↦ quotientSheafDesc r c.pt c.π.hom (congrArg (fun k ↦ k.hom) c.condition)) ?_ ?_
  · intro c
    apply Sheaf.hom_ext
    exact toQuotientSheaf_quotientSheafDesc r _ _ _
  · intro c m hm
    exact quotientSheafDesc_unique r _ _ _ m (congrArg (fun k ↦ k.hom) hm)

/-! ### Epimorphisms with an étale kernel pair -/

/-- A property of morphisms of algebraic spaces which is local on the target for the fpqc topology
descends along a surjective, flat and locally finitely presented base change. -/
private theorem property_of_fppf_pullback
    (P : MorphismProperty (AlgebraicSpaces B S hS))
    [P.IsLocalAtTarget (Topology.precoverage.{u, 0} .fpqc B S hS)]
    {A X Z Y : AlgebraicSpaces B S hS}
    (a : A ⟶ X) (b : A ⟶ Z) (f : X ⟶ Y) (q : Z ⟶ Y)
    (h : IsPullback a b f q) (hq : IsSurjective B S hS q.hom)
    (hqf : IsFlat B S hS q.hom)
    (hql : IsLocallyOfFinitePresentation B S hS q.hom)
    (hb : P b) : P f := by
  have hcov : IsFppfCovering B S hS (fun _ : PUnit.{1} ↦ Z.obj) (fun _ ↦ q.hom) := by
    refine ⟨Y.property, fun _ ↦ Z.property, fun _ ↦ hqf, fun _ ↦ hql, ?_⟩
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy⟩ := hq x
    exact Set.mem_iUnion.mpr ⟨PUnit.unit, y, hy⟩
  have hfpqc := isFpqcCovering_of_isFppfCovering B S hS _ _ hcov
  let R := Presieve.ofArrows (fun _ : PUnit.{1} ↦ Z) (fun _ ↦ q)
  have hR : R ∈ Topology.precoverage.{u, 0} .fpqc B S hS Y :=
    ⟨PUnit.{1}, (fun _ ↦ Z), (fun _ ↦ q), rfl, Y.property, (fun _ ↦ Z.property), hfpqc⟩
  apply MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := P) hR
  rintro T g _ ⟨i⟩
  let e := (IsPullback.of_hasPullback f q).isoIsPullback _ _ h
  have he : e.hom ≫ b = pullback.snd f q :=
    (IsPullback.of_hasPullback f q).isoIsPullback_hom_snd _ _ h
  rw [← he]
  exact (P.cancel_left_of_respectsIso e.hom b).mpr hb

/-- A property of morphisms of algebraic spaces which is local on the target for the fpqc topology
is kept by an isomorphism of the target among the sheaves of sets. -/
private theorem property_comp_iso (P : MorphismProperty (AlgebraicSpaces B S hS))
    [P.IsLocalAtTarget (Topology.precoverage.{u, 0} .fpqc B S hS)] {X : AlgebraicSpaces B S hS}
    {F G : Sheaf (BigFppfOver.topology B S hS) (Type u)} (hF : IsAlgebraicSpace B S hS F.obj)
    (hG : IsAlgebraicSpace B S hS G.obj) (f : X.obj ⟶ F.obj) (e : F ≅ G)
    (hf : P (ObjectProperty.homMk f : X ⟶ ⟨F.obj, hF⟩)) :
    P (ObjectProperty.homMk (f ≫ e.hom.hom) : X ⟶ ⟨G.obj, hG⟩) :=
  MorphismProperty.RespectsIso.postcomp P (ObjectProperty.isoMk _
    ((sheafToPresheaf _ (Type u)).mapIso e) : (⟨F.obj, hF⟩ : AlgebraicSpaces B S hS) ≅
    ⟨G.obj, hG⟩).hom _ hf

/-- The base scheme is a terminal object of the category of algebraic spaces and of that of
presheaves. -/
private def terminalAlgebraicSpace :
    Σ T : AlgebraicSpaces B S hS, IsTerminal T × IsTerminal T.obj := by
  let T : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
  have hT : IsTerminal T := Over.mkIdTerminal
  let hTp := hT.isTerminalObj yoneda T
  let A : AlgebraicSpaces B S hS := ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩
  refine ⟨A, IsTerminal.ofUniqueHom (fun X ↦ ObjectProperty.homMk (hTp.from X.obj)) ?_, hTp⟩
  exact fun X f ↦ ObjectProperty.hom_ext _ (hTp.hom_ext _ _)

section Quotient

variable {B S hS} {R X : AlgebraicSpaces B S hS} {s t : R ⟶ X}
  {Q : Sheaf (BigFppfOver.topology B S hS) (Type u)} {q : (algebraicSpacesToSheaf B S hS).obj X ⟶ Q}

/-- A kernel pair of algebraic spaces is an equivalence relation. -/
private theorem exists_preRelation_of_isKernelPair (h : IsKernelPair q
      ((algebraicSpacesToSheaf B S hS).map s) ((algebraicSpacesToSheaf B S hS).map t)) :
    ∃ (T : AlgebraicSpaces B S hS) (a : R ⟶ T) (b : X ⟶ T)
      (r : PreRelation (Over.mk a.hom) (Over.mk b.hom)), r.target.left = s.hom ∧
        r.source.left = t.hom ∧ IsEquivalenceRelation r.target r.source := by
  obtain ⟨T, hT, hTp⟩ := terminalAlgebraicSpace B S hS
  let s' : Over.mk (hT.from R).hom ⟶ Over.mk (hT.from X).hom :=
    Over.homMk s.hom (congrArg (·.hom) (hT.hom_ext (s ≫ hT.from X) (hT.from R)))
  let t' : Over.mk (hT.from R).hom ⟶ Over.mk (hT.from X).hom :=
    Over.homMk t.hom (congrArg (·.hom) (hT.hom_ext (t ≫ hT.from X) (hT.from R)))
  have : (Over.forget T.obj).Full := (Over.equivalenceOfIsTerminal hTp).fullyFaithfulFunctor.full
  let r : PreRelation (Over.mk (hT.from R).hom) (Over.mk (hT.from X).hom) := prod.lift s' t'
  have hs : r.target = s' := prod.lift_fst _ _
  have ht : r.source = t' := prod.lift_snd _ _
  refine ⟨T, _, _, r, congrArg (·.left) hs, congrArg (·.left) ht, ?_⟩
  rw [hs, ht]
  have hT' : HasLimitsOfShape WalkingCospan (Over T.obj) := Over.hasLimitsOfShape_of_isConnected
  have : HasPullback t' s' := hT'.has_limit _
  exact (equivalenceRelationOfIsKernelPairMap (Over.forget T.obj) s' t' q.hom
    (h.map (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u)))).isEquivalenceRelation

/-- An epimorphism of sheaves from an algebraic space, whose kernel pair is a pre-relation `r`, is
the quotient map of `r`. -/
private theorem exists_iso_quotientSheaf [Epi q] (h : IsKernelPair q
      ((algebraicSpacesToSheaf B S hS).map s) ((algebraicSpacesToSheaf B S hS).map t))
    {T : AlgebraicSpaces B S hS} {a : R ⟶ T} {b : X ⟶ T}
    (r : PreRelation (Over.mk a.hom) (Over.mk b.hom)) (hs : r.target.left = s.hom)
    (ht : r.source.left = t.hom) :
    ∃ e : quotientSheaf r ≅ Q, toQuotientSheaf r ≫ e.hom.hom = q.hom := by
  have h' : IsKernelPair q
      ((algebraicSpacesToSheaf B S hS).map (ObjectProperty.homMk r.target.left : R ⟶ X))
      ((algebraicSpacesToSheaf B S hS).map (ObjectProperty.homMk r.source.left : R ⟶ X)) := by
    rw [hs, ht]
    exact h
  let hc := h'.toCoequalizer (regularEpiOfEpi q)
  exact ⟨(isColimitQuotientSheaf B S hS r).coconePointUniqueUpToIso hc, congrArg (·.hom)
    ((isColimitQuotientSheaf B S hS r).comp_coconePointUniqueUpToIso_hom hc .one)⟩

/-- Let `q : X ⟶ Q` be an epimorphism of sheaves of sets from an algebraic space, whose kernel pair
consists of two étale morphisms of algebraic spaces.  Then `Q` is an algebraic space and `q` is
étale. -/
private theorem isAlgebraicSpace_and_isEtale_of_isKernelPair [Epi q] (h : IsKernelPair q
      ((algebraicSpacesToSheaf B S hS).map s) ((algebraicSpacesToSheaf B S hS).map t))
    (hs : IsEtale B S hS s.hom) (ht : IsEtale B S hS t.hom) :
    IsAlgebraicSpace B S hS Q.obj ∧ IsEtale B S hS q.hom := by
  obtain ⟨T, a, b, r, hrs, hrt, hr⟩ := exists_preRelation_of_isKernelPair h
  obtain ⟨e, he⟩ := exists_iso_quotientSheaf h r hrs hrt
  obtain ⟨hqa, hqf, hql⟩ := isAlgebraicSpace_quotient_of_etale B S hS r (hrt ▸ ht) (hrs ▸ hs)
  have hQ : IsAlgebraicSpace B S hS Q.obj :=
    isAlgebraicSpace_of_iso B S hS ((sheafToPresheaf _ (Type u)).mapIso e) hqa
  let W : AlgebraicSpaces B S hS := ⟨Q.obj, hQ⟩
  have hflat : IsFlat B S hS q.hom := he ▸ @property_comp_iso B S hS
    (fun _ _ k ↦ IsFlat B S hS k.hom)
    (isFlat_isLocalAtTarget_fpqc.{u, 0} B S hS) _ _ _ hqa hQ _ e hqf
  have hlfp : IsLocallyOfFinitePresentation B S hS q.hom :=
    he ▸ @property_comp_iso B S hS (fun _ _ k ↦ IsLocallyOfFinitePresentation B S hS k.hom)
      (isLocallyOfFinitePresentation_isLocalAtTarget_fpqc.{u, 0} B S hS) _ _ _ hqa hQ _ e hql
  have hsurj : IsSurjective B S hS q.hom := by
    have : IsIso e.hom.hom := inferInstanceAs (IsIso ((sheafToPresheaf _ (Type u)).map e.hom))
    have h' := (pointsMap_surjective_of_isIso B S hS e.hom.hom).comp
      (isSurjective_toQuotientSheaf r)
    rwa [← pointsMap_comp, he] at h'
  exact ⟨hQ, @property_of_fppf_pullback B S hS (fun _ _ k ↦ IsEtale B S hS k.hom)
    (isEtale_isLocalAtTarget_fpqc.{u, 0} B S hS) R X X W s t (ObjectProperty.homMk q.hom)
    (ObjectProperty.homMk q.hom) (IsPullback.of_map_of_faithful (algebraicSpacesToSheaf B S hS) h)
    hsurj hflat hlfp ht⟩

end Quotient

/-! ### The pushout -/

/-- Let `Q` be the pushout of `i : A ⟶ V` and `g : A ⟶ U` among the sheaves of sets, with `A`, `U`
and `V` algebraic spaces, and suppose that the square is also a pullback.  If `i` and `g` are étale,
`U ⟶ Q` is a monomorphism and `V ×_Q V` is an algebraic space with étale projections, then `Q` is an
algebraic space and `V ⟶ Q` and `U ⟶ Q` are étale. -/
private theorem isAlgebraicSpace_and_isEtale_of_isPushout {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {A R U V Q : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    (hA : IsAlgebraicSpace B S hS A.obj) (hR : IsAlgebraicSpace B S hS R.obj)
    (hU : IsAlgebraicSpace B S hS U.obj) (hV : IsAlgebraicSpace B S hS V.obj) {i : A ⟶ V}
    {g : A ⟶ U}
    {f : V ⟶ Q} {j : U ⟶ Q} [Mono j] (h : IsPushout i g f j) (h' : IsPullback i g f j)
    {v₁ v₂ : R ⟶ V} (hv : IsPullback v₁ v₂ f f) (hi : IsEtale B S hS i.hom)
    (hg : IsEtale B S hS g.hom)
    (hv₁ : IsEtale B S hS v₁.hom) (hv₂ : IsEtale B S hS v₂.hom) :
    IsAlgebraicSpace B S hS Q.obj ∧ IsEtale B S hS f.hom ∧ IsEtale B S hS j.hom := by
  let E := algebraicSpacesToSheaf B S hS
  have hX := isAlgebraicSpace_coprod B S hS hU hV
  have hUA := isAlgebraicSpace_coprod B S hS hU hA
  have hAR := isAlgebraicSpace_coprod B S hS hA hR
  have hid (F : Sheaf (BigFppfOver.topology B S hS) (Type u)) : IsEtale B S hS (𝟙 F : F ⟶ F).hom :=
    isEtale_id B S hS F.obj
  let q : E.obj ⟨_, hX⟩ ⟶ Q := coprod.desc j f
  have : Epi q := epi_coprod_desc_of_isPushout h
  obtain ⟨hQ, hq⟩ := isAlgebraicSpace_and_isEtale_of_isKernelPair
    (R := ⟨_, isAlgebraicSpace_coprod B S hS hUA hAR⟩) (X := ⟨_, hX⟩) (q := q)
    (s := ObjectProperty.homMk (coprod.map (coprod.desc (𝟙 U) g) (coprod.desc i v₂)).hom)
    (t := ObjectProperty.homMk (coprod.desc (coprod.map (𝟙 U) i) (coprod.map g v₁)).hom)
    (isPullback_coprod_desc_self h' hv)
    (isEtale_coprod_map B S hS hUA hAR hU hV (isEtale_coprod_desc B S hS hU hA hU (hid U) hg)
      (isEtale_coprod_desc B S hS hA hR hV hi hv₂))
    (isEtale_coprod_desc B S hS hUA hAR hX (isEtale_coprod_map B S hS hU hA hU hV (hid U) hi)
      (isEtale_coprod_map B S hS hA hR hU hV hg hv₁))
  have hι := coproductIncl_isOpenImmersion B S hS (pairFunction U V) _
    (fun k ↦ (BinaryCofan.mk coprod.inl coprod.inr).ι.app ⟨k⟩) (coprodIsCoprod _ _)
  have hf := isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS (hι .right)) hq
  have hj := isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS (hι .left)) hq
  exact ⟨hQ, (coprod.inr_desc j f : _ = f) ▸ hf, (coprod.inl_desc j f : _ = j) ▸ hj⟩

section Pushout

variable {B S hS} {A U V : AlgebraicSpaces B S hS} {i : A ⟶ V} [Mono i.hom] {g : A ⟶ U}

/-- A monomorphism of algebraic spaces is a monomorphism of sheaves of sets. -/
private instance mono_algebraicSpacesToSheaf_map : Mono ((algebraicSpacesToSheaf B S hS).map i) :=
  Functor.mono_of_mono_map (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u))
    (inferInstanceAs (Mono i.hom))

/-- Let `g : A ⟶ U` be étale, `D` the complement of the diagonal in `A ×_U A`, and `W` the pushout
of `i : A ⟶ V` and `g` among the sheaves of sets.  Then `V ×_W V` is the coproduct of `V` and `D`.
-/
private theorem isPullback_sheafPushout_offDiagonal (hg : IsEtale B S hS g.hom)
    {D : AlgebraicSpaces B S hS} (d : D ⟶ AlgebraicSpaces.fiberProduct B S hS g g)
    (hd : IsOpenImmersion B S hS d.hom) (hD : Set.range (pointsMap B S hS D.obj d.hom) =
      (Set.range (pointsMap B S hS A.obj (pullback.diagonal g.hom)))ᶜ)
    {W : Sheaf (BigFppfOver.topology B S hS) (Type u)}
    {f : (algebraicSpacesToSheaf B S hS).obj V ⟶ W} {j : (algebraicSpacesToSheaf B S hS).obj U ⟶ W}
    (h : IsPushout ((algebraicSpacesToSheaf B S hS).map i) ((algebraicSpacesToSheaf B S hS).map g)
      f j) :
    IsPullback (coprod.desc (𝟙 _) ((algebraicSpacesToSheaf B S hS).map
        (d ≫ ObjectProperty.homMk (pullback.fst g.hom g.hom)) ≫
          (algebraicSpacesToSheaf B S hS).map i))
      (coprod.desc (𝟙 _) ((algebraicSpacesToSheaf B S hS).map
        (d ≫ ObjectProperty.homMk (pullback.snd g.hom g.hom)) ≫
          (algebraicSpacesToSheaf B S hS).map i))
      f f := by
  let E := algebraicSpacesToSheaf B S hS
  let P := AlgebraicSpaces.fiberProduct B S hS g g
  let p₁ : P ⟶ A := ObjectProperty.homMk (pullback.fst g.hom g.hom)
  let p₂ : P ⟶ A := ObjectProperty.homMk (pullback.snd g.hom g.hom)
  let δ : A ⟶ P := ObjectProperty.homMk (pullback.diagonal g.hom)
  have hP : IsPullback (E.map p₁) (E.map p₂) (E.map g) (E.map g) :=
    IsPullback.of_map_of_faithful (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u))
      (IsPullback.of_hasPullback g.hom g.hom)
  let hc := isColimitBinaryCofanOfCompl B S hS δ d
    (isOpenImmersion_diagonal_of_isUnramified B S hS A.2 U.2 g.hom
      (isUnramified_of_isEtale B S hS hg))
    hd hD
  let e : E.obj A ⨿ E.obj D ≅ E.obj P := (coprodIsCoprod _ _).coconePointUniqueUpToIso hc
  have he₁ : coprod.inl ≫ e.hom = E.map δ :=
    (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom hc ⟨.left⟩
  have he₂ : coprod.inr ≫ e.hom = E.map d :=
    (coprodIsCoprod _ _).comp_coconePointUniqueUpToIso_hom hc ⟨.right⟩
  have hδ {p : P ⟶ A} (hp : δ ≫ p = 𝟙 A) :
      coprod.desc (𝟙 (E.obj A)) (E.map (d ≫ p)) = e.hom ≫ E.map p := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc, reassoc_of% he₁, ← E.map_comp, hp, E.map_id]
    · rw [coprod.inr_desc, reassoc_of% he₂, E.map_comp]
  have hAD : IsPullback (coprod.desc (𝟙 (E.obj A)) (E.map (d ≫ p₁)))
      (coprod.desc (𝟙 (E.obj A)) (E.map (d ≫ p₂))) (E.map g) (E.map g) := by
    rw [hδ (p := p₁) (ObjectProperty.hom_ext _ (pullback.diagonal_fst g.hom)),
      hδ (p := p₂) (ObjectProperty.hom_ext _ (pullback.diagonal_snd g.hom))]
    exact hP.of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
      (Category.comp_id _).symm ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact isPullback_coprod_kernelPair h hAD

/-- The pushout among the sheaves of sets of an open immersion `i : A ⟶ V` and a separated étale
morphism `g : A ⟶ U` is an algebraic space `W`, the square is also a pullback, `V ⟶ W` is étale and
`U ⟶ W` is an étale monomorphism. -/
private theorem exists_isPushout_sheaf (hi : IsOpenImmersion B S hS i.hom)
    (hg : IsEtale B S hS g.hom) (hgs : IsSeparated B S hS g.hom) :
    ∃ (W : AlgebraicSpaces B S hS) (f : V ⟶ W) (j : U ⟶ W),
      IsPushout ((algebraicSpacesToSheaf B S hS).map i) ((algebraicSpacesToSheaf B S hS).map g)
        ((algebraicSpacesToSheaf B S hS).map f) ((algebraicSpacesToSheaf B S hS).map j) ∧
      IsPullback i g f j ∧ Mono j.hom ∧ IsEtale B S hS f.hom ∧ IsEtale B S hS j.hom := by
  let E := algebraicSpacesToSheaf B S hS
  obtain ⟨D, d, hd, hD⟩ := exists_offDiagonal B S hS g hgs
  let p₁ : AlgebraicSpaces.fiberProduct B S hS g g ⟶ A :=
    ObjectProperty.homMk (pullback.fst g.hom g.hom)
  let p₂ : AlgebraicSpaces.fiberProduct B S hS g g ⟶ A :=
    ObjectProperty.homMk (pullback.snd g.hom g.hom)
  have hp : IsPullback p₁ p₂ g g := AlgebraicSpaces.isPullback_fiberProduct B S hS g g
  have hQ := IsPushout.of_hasPushout (E.map i) (E.map g)
  have hQp := Adhesive.isPullback_of_isPushout_of_mono_left hQ
  have : Mono (pushout.inr (E.map i) (E.map g)) := Adhesive.mono_of_isPushout_of_mono_left hQ
  have hi' := isEtale_of_isOpenImmersion B S hS hi
  have hv {p : AlgebraicSpaces.fiberProduct B S hS g g ⟶ A} (hp : IsEtale B S hS p.hom) :
      IsEtale B S hS (coprod.desc (𝟙 (E.obj V)) (E.map (d ≫ p) ≫ E.map i)).hom :=
    isEtale_coprod_desc B S hS V.2 D.2 V.2 (isEtale_id B S hS V.1)
      (isEtale_comp B S hS (isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hd) hp) hi')
  obtain ⟨hW, hf, hj⟩ := isAlgebraicSpace_and_isEtale_of_isPushout A.2
    (isAlgebraicSpace_coprod B S hS (F := E.obj V) (G := E.obj D) V.2 D.2) U.2 V.2 hQ hQp
    (isPullback_sheafPushout_offDiagonal hg d hd hD hQ) hi' hg
    (hv (isEtale_snd_of_isPullback B S hS hp.flip hg)) (hv (isEtale_snd_of_isPullback B S hS hp hg))
  exact ⟨⟨_, hW⟩, ObjectProperty.homMk (pushout.inl (E.map i) (E.map g)).hom,
    ObjectProperty.homMk (pushout.inr (E.map i) (E.map g)).hom, hQ,
    IsPullback.of_map_of_faithful E hQp,
    Functor.map_mono (sheafToPresheaf _ (Type u)) (pushout.inr (E.map i) (E.map g)), hf, hj⟩

variable {W : AlgebraicSpaces B S hS} {f : V ⟶ W} {j : U ⟶ W}

/-- Let `W` be the pushout of `i : A ⟶ V` and `g : A ⟶ U` among the sheaves of sets.  Over a closed
subspace `Z` of `W` which does not meet `U`, the morphism `V ⟶ W` is an isomorphism. -/
private theorem isIso_fromPreimage_of_isPushout (h : IsPushout
      ((algebraicSpacesToSheaf B S hS).map i) ((algebraicSpacesToSheaf B S hS).map g)
      ((algebraicSpacesToSheaf B S hS).map f) ((algebraicSpacesToSheaf B S hS).map j))
    {Z : Subfunctor W.obj} (hZ : IsClosedSubspace B S hS Z)
    (hZj : Disjoint (Set.range (pointsMap B S hS U.obj j.hom))
      (Set.range (pointsMap B S hS _ Z.ι))) :
    IsIso (Z.fromPreimage f.hom) := by
  let E := algebraicSpacesToSheaf B S hS
  let sp {X : AlgebraicSpaces B S hS} (k : X ⟶ W) : AlgebraicSpaces B S hS :=
    ⟨(Z.preimage k.hom).toFunctor, (isClosedSubspace_preimage B S hS k.hom Z W.2 X.2 hZ).1⟩
  have hsq {X : AlgebraicSpaces B S hS} (k : X ⟶ W) :
      IsPullback (⟨Z.fromPreimage k.hom⟩ : E.obj (sp k) ⟶ E.obj ⟨Z.toFunctor, hZ.1⟩)
        (⟨(Z.preimage k.hom).ι⟩ : E.obj (sp k) ⟶ E.obj X) (⟨Z.ι⟩ : _ ⟶ E.obj W) (E.map k) :=
    IsPullback.of_map_of_faithful (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u))
      (Subfunctor.isPullback_preimage k.hom Z)
  have := isIso_pullback_of_initial_other_leg (E.map i) (E.map g) (E.map f) (E.map j) h _ _ _ _ _
    (hsq f) (hsq j) (isInitialSheafOfIsEmptyPoints B S hS (sp j)
      (isEmpty_points_preimage_of_disjoint_range B S hS j.hom Z hZj))
  exact inferInstanceAs (IsIso ((sheafToPresheaf (BigFppfOver.topology B S hS) (Type u)).map
    (⟨Z.fromPreimage f.hom⟩ : E.obj (sp f) ⟶ E.obj ⟨Z.toFunctor, hZ.1⟩)))

/-- Let `W` be the pushout of `i : A ⟶ V` and `g : A ⟶ U` among the sheaves of sets.  If `V ⟶ W` is
étale and `U ⟶ W` an open immersion, then `(U ⊆ W, V ⟶ W)` is an elementary distinguished square. -/
private theorem isElementaryDistinguishedSquare_of_isPushout (h : IsPushout
      ((algebraicSpacesToSheaf B S hS).map i) ((algebraicSpacesToSheaf B S hS).map g)
      ((algebraicSpacesToSheaf B S hS).map f) ((algebraicSpacesToSheaf B S hS).map j))
    (hf : IsEtale B S hS f.hom) (hj : IsOpenImmersion B S hS j.hom) :
    IsElementaryDistinguishedSquare B S hS W.2 (Subfunctor.range j.hom) f.hom := by
  have : Mono j.hom := mono_of_isOpenImmersion B S hS _ hj
  have hU := isOpenSubspace_subfunctorRange B S hS U.2 hj
  have hr : Set.range (pointsMap B S hS _ (Subfunctor.range j.hom).ι) =
      Set.range (pointsMap B S hS _ j.hom) := by
    conv_rhs => rw [← Subfunctor.toRange_ι j.hom, pointsMap_comp,
      (pointsMap_surjective_of_isIso B S hS (Subfunctor.toRange j.hom)).range_comp]
  have hc : IsClosed (Set.range (pointsMap B S hS _ (Subfunctor.range j.hom).ι))ᶜ := by
    rw [← openSubspacesOrderIso_apply B S hS W.obj W.2 ⟨_, hU⟩]
    exact (openSubspacesOrderIso B S hS W.obj W.2 ⟨_, hU⟩).isOpen.isClosed_compl
  refine ⟨V.2, hU, hf, hc, isIso_fromPreimage_of_isPushout h
    (isClosedSubspace_reducedClosedSubspace B S hS W.obj W.2 _ hc) ?_⟩
  rw [range_pointsMap_ι_reducedClosedSubspace B S hS W.obj W.2 _ hc, hr]
  exact disjoint_compl_right

end Pushout

/-- Let `V'` be an open subspace of an algebraic space `V` and `f' : V' ⟶ U` a separated étale
morphism of algebraic spaces.  Then `V' ⟶ V` and `f'` have a pushout `W`, the morphism `U ⟶ W` is an
isomorphism onto an open subspace, and this subspace and `V ⟶ W` form an elementary distinguished
square. -/
@[stacks 0DVJ]
theorem exists_pushout_isElementaryDistinguishedSquare
    (U V : AlgebraicSpaces B S hS) (V' : Subfunctor V.obj)
    (hV' : IsOpenSubspace B S hS V') (f' : V'.toFunctor ⟶ U.obj)
    (hf' : IsEtale B S hS f') (hf'sep : IsSeparated B S hS f') :
    ∃ (W : AlgebraicSpaces B S hS) (Uw : Subfunctor W.obj) (e : U.obj ≅ Uw.toFunctor)
      (f : V ⟶ W),
      IsElementaryDistinguishedSquare B S hS W.property Uw f.hom ∧
        IsPushout
          (ObjectProperty.homMk V'.ι :
            (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ V)
          (ObjectProperty.homMk f' :
            (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ U)
          f (ObjectProperty.homMk (e.hom ≫ Uw.ι) : U ⟶ W) := by
  let i : (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ V := ObjectProperty.homMk V'.ι
  have : Mono i.hom := inferInstanceAs (Mono V'.ι)
  obtain ⟨W, f, j, h, -, hjm, hf, hj⟩ := exists_isPushout_sheaf (i := i)
    (g := (ObjectProperty.homMk f' : (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ U))
    hV'.2 hf' hf'sep
  refine ⟨W, Subfunctor.range j.hom, asIso (Subfunctor.toRange j.hom), f,
    isElementaryDistinguishedSquare_of_isPushout h hf
      (isOpenImmersion_of_isEtale_of_mono B S hS j.hom U.2 W.2 hj hjm), ?_⟩
  have he : (ObjectProperty.homMk ((asIso (Subfunctor.toRange j.hom)).hom ≫
      (Subfunctor.range j.hom).ι) : U ⟶ W) = j := ObjectProperty.hom_ext _ (Subfunctor.toRange_ι _)
  rw [he]
  exact IsPushout.of_map_of_faithful (algebraicSpacesToSheaf B S hS) h

/-- Let `V'` be an open subspace of an algebraic space `V` and `f' : V' ⟶ U` a separated étale
morphism of algebraic spaces.  Then every pushout square of `V' ⟶ V` and `f'` in the category of
algebraic spaces is cartesian. -/
theorem isPullback_of_isPushout_of_isEtale_of_isSeparated
    {U V P : AlgebraicSpaces B S hS} (V' : Subfunctor V.obj)
    (hV' : IsOpenSubspace B S hS V') (f' : V'.toFunctor ⟶ U.obj)
    (hf' : IsEtale B S hS f') (hf'sep : IsSeparated B S hS f') {fV : V ⟶ P} {fU : U ⟶ P}
    (hP : IsPushout
      (ObjectProperty.homMk V'.ι : (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ V)
      (ObjectProperty.homMk f' : (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ U)
      fV fU) :
    IsPullback V'.ι f' fV.hom fU.hom := by
  let i : (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ V := ObjectProperty.homMk V'.ι
  have : Mono i.hom := inferInstanceAs (Mono V'.ι)
  obtain ⟨W, f, j, h, hpb, -, -, -⟩ := exists_isPushout_sheaf (i := i)
    (g := (ObjectProperty.homMk f' : (⟨V'.toFunctor, hV'.1⟩ : AlgebraicSpaces B S hS) ⟶ U))
    hV'.2 hf' hf'sep
  have hW := IsPushout.of_map_of_faithful (algebraicSpacesToSheaf B S hS) h
  have hpb' : IsPullback i (ObjectProperty.homMk f' : (⟨V'.toFunctor, hV'.1⟩ :
      AlgebraicSpaces B S hS) ⟶ U) fV fU := hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (hW.isoIsPushout _ _ hP) (by simp) (by simp) (by simp) (by simp)
  exact hpb'.map (ObjectProperty.ι _)

end AlgebraicGeometry.Space

end
