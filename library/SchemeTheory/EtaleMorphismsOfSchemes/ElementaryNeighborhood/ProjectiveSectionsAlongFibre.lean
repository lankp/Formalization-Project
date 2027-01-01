/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/ProjectiveSectionsAlongFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPrecomposition
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhood.ProjectiveSectionsFlatAtPoint
public import SchemeTheory.MoreOnMorphisms.AffineCohomologyVanishing.InternalHom
public import SchemeTheory.MoreOnMorphisms.Henselization
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.LocallyProjectivePullback
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Projective sections on an affine étale cover of a whole fibre

Projectivity of the global sections survives the base change of each chart and is inherited by the
finite disjoint union, being a finite direct product there (Tag 05A3).

## Main definitions

* `AlgebraicGeometry.componentModuleIso`: the restriction to one component of the pullback of a
  module along a morphism out of a coproduct is the pullback along that component's own morphism.
* `AlgebraicGeometry.componentSectionIso`: sections of the pullback of a module over the image of
  one component of a coproduct are the global sections of the pullback along that component's
  morphism.

## Main results

* `AlgebraicGeometry.exists_elementary_pointed_projective_cover`: in pointed form.

## References

* [Stacks Project, Tag 05KW](https://stacks.math.columbia.edu/tag/05KW)
* [Stacks Project, Tag 05ID](https://stacks.math.columbia.edu/tag/05ID)
* [Stacks Project, Tag 057B](https://stacks.math.columbia.edu/tag/057B)
* [Stacks Project, Tag 05A3](https://stacks.math.columbia.edu/tag/05A3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- Sections of a sheaf of modules over the empty open are trivial. -/
lemma subsingleton_sections_bot (X : Scheme.{u}) (M : X.Modules) :
    Subsingleton Γ(M, ⊥) :=
  Module.subsingleton Γ(X, ⊥) Γ(M, ⊥)

/-- Sections of a module on a coproduct of schemes are determined by, and may be prescribed
independently through, their restrictions to the components. -/
lemma sigma_sections_bijective {ι : Type u} (B : ι → Scheme.{u})
    (M : (∐ B).Modules) :
    Function.Bijective (fun (s : Γ(M, ⊤)) (i : ι) ↦
      M.presheaf.map (homOfLE (le_top : Sigma.ι B i ''ᵁ ⊤ ≤ ⊤)).op s) := by
  classical
  let O (i : ι) : (∐ B).Opens := Sigma.ι B i ''ᵁ ⊤
  have hO : ⨆ i, O i = ⊤ := by
    simp only [O, Scheme.Hom.image_top_eq_opensRange]
    exact (sigmaOpenCover B).iSup_opensRange
  let G : TopCat.Sheaf Ab (∐ B).toTopCat := ⟨M.presheaf, M.isSheaf⟩
  have : Subsingleton Γ(M, ⊥) := subsingleton_sections_bot _ M
  have hcompat (sf : ∀ i, Γ(M, O i)) :
      TopCat.Presheaf.IsCompatible G.1 O sf := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rfl
    · have hd : O i ⊓ O j = ⊥ := by
        simpa only [O, Scheme.Hom.image_top_eq_opensRange] using
          (disjoint_iff.mp (disjoint_opensRange_sigmaι B i j hij))
      have : Subsingleton (G.obj.obj (Opposite.op (O i ⊓ O j))) := by
        rw [hd]
        exact subsingleton_sections_bot _ M
      exact Subsingleton.elim _ _
  constructor
  · intro s t h
    obtain ⟨gl, _, huniq⟩ := G.existsUnique_gluing' O ⊤
      (fun i ↦ homOfLE le_top) (by rw [hO])
      (fun i ↦ M.presheaf.map (homOfLE le_top).op s) (hcompat _)
    exact (huniq s fun _ ↦ rfl).trans (huniq t fun i ↦ (congrFun h i).symm).symm
  · intro sf
    obtain ⟨gl, hgl, _⟩ := G.existsUnique_gluing' O ⊤
      (fun i ↦ homOfLE le_top) (by rw [hO]) sf (hcompat sf)
    exact ⟨gl, funext hgl⟩

/-- The restriction to one component of the pullback of a module along a morphism out of a coproduct
is the pullback along that component's own morphism. -/
def componentModuleIso {ι : Type u} (Y : ι → Scheme.{u})
    {X : Scheme.{u}} (g₀ : ∀ i, Y i ⟶ X) (F : X.Modules) (i : ι) :
    let g : (∐ Y) ⟶ X := Sigma.desc g₀
    let j : Y i ⟶ ∐ Y := Sigma.ι Y i
    (((Scheme.Modules.pullback g).obj F).restrict j) ≅
      (Scheme.Modules.pullback (g₀ i)).obj F := by
  let g : (∐ Y) ⟶ X := Sigma.desc g₀
  let j : Y i ⟶ ∐ Y := Sigma.ι Y i
  let M := (Scheme.Modules.pullback g).obj F
  let e₁ : M.restrict j ≅ (Scheme.Modules.pullback j).obj M :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app M
  let e₂ : (Scheme.Modules.pullback j).obj M ≅
      (Scheme.Modules.pullback (j ≫ g)).obj F :=
    (Scheme.Modules.pullbackComp j g).app F
  let e₃ : (Scheme.Modules.pullback (j ≫ g)).obj F ≅
      (Scheme.Modules.pullback (g₀ i)).obj F :=
    (Scheme.Modules.pullbackCongr (by simp [j, g])).app F
  exact e₁ ≪≫ e₂ ≪≫ e₃

/-- Sections of the pullback of a module over the image of one component of a coproduct are the
global sections of the pullback along that component's morphism. -/
def componentSectionIso {ι : Type u} (Y : ι → Scheme.{u})
    {X : Scheme.{u}} (g₀ : ∀ i, Y i ⟶ X) (F : X.Modules) (i : ι) :
    let g : (∐ Y) ⟶ X := Sigma.desc g₀
    let j : Y i ⟶ ∐ Y := Sigma.ι Y i
    let M := (Scheme.Modules.pullback g).obj F
    Γ(M, j ''ᵁ ⊤) ≅ Γ((Scheme.Modules.pullback (g₀ i)).obj F, ⊤) := by
  let g : (∐ Y) ⟶ X := Sigma.desc g₀
  let j : Y i ⟶ ∐ Y := Sigma.ι Y i
  let M := (Scheme.Modules.pullback g).obj F
  let e := componentModuleIso Y g₀ F i
  let e₁ : Γ(M, j ''ᵁ ⊤) ≅ Γ(M.restrict j, ⊤) :=
    (M.restrictAppIso j ⊤).symm
  let e₂ : Γ(M.restrict j, ⊤) ≅ Γ((Scheme.Modules.pullback (g₀ i)).obj F, ⊤) :=
    asIso (e.hom.app ⊤)
  exact e₁ ≪≫ e₂

/-- The map on global sections induced by an open immersion is restriction followed by the canonical
identification of sections over the image. -/
lemma open_appTop_eq_restrict {Y Z : Scheme.{u}} (j : Y ⟶ Z)
    [IsOpenImmersion j] (r : Γ(Z, ⊤)) :
    j.appTop.hom r = (j.appIso ⊤).hom
      (Z.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op r) := by
  have hh : j.appTop ≫ (j.appIso ⊤).inv =
      Z.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op := by
    convert j.app_appIso_inv ⊤ using 1 <;> rfl
  calc
    j.appTop.hom r = (j.appIso ⊤).hom ((j.appIso ⊤).inv (j.appTop.hom r)) := by simp
    _ = (j.appIso ⊤).hom (Z.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op r) := by
      congr 1
      exact congrArg (fun q : Γ(Z, ⊤) ⟶ Γ(Z, j ''ᵁ ⊤) ↦ q.hom r) hh

/-- The identification of component sections is semilinear over the identification of component
functions. -/
lemma componentSectionIso_smul {ι : Type u} (Y : ι → Scheme.{u})
    {X : Scheme.{u}} (g₀ : ∀ i, Y i ⟶ X) (F : X.Modules) (i : ι)
    (r : Γ(∐ Y, Sigma.ι Y i ''ᵁ ⊤))
    (x : Γ((Scheme.Modules.pullback (Sigma.desc g₀)).obj F, Sigma.ι Y i ''ᵁ ⊤)) :
    (componentSectionIso Y g₀ F i).hom (r • x) =
      ((Sigma.ι Y i).appIso ⊤).hom r • (componentSectionIso Y g₀ F i).hom x := by
  let j : Y i ⟶ ∐ Y := Sigma.ι Y i
  let M := (Scheme.Modules.pullback (Sigma.desc g₀)).obj F
  let e := componentModuleIso Y g₀ F i
  change (e.hom.app ⊤) ((M.restrictAppIso j ⊤).inv (r • x)) =
    (j.appIso ⊤).hom r • (e.hom.app ⊤) ((M.restrictAppIso j ⊤).inv x)
  rw [Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.Hom.app_smul]

/-- Restricting a global section of the pullback to one component intertwines the scalar action of
an external base, taken along a morphism out of the coproduct, with the action taken along the
component's own morphism to that base. -/
lemma componentSectionMap_smul {ι : Type u} (Y : ι → Scheme.{u})
    {X T : Scheme.{u}} (g₀ : ∀ i, Y i ⟶ X) (F : X.Modules)
    (h : (∐ Y) ⟶ T) {i : ι} {B : Scheme.{u}}
    (k : Y i ⟶ B) (b : B ⟶ T)
    (hcomm : Sigma.ι Y i ≫ h = k ≫ b)
    (r : Γ(T, ⊤))
    (x : Γ((Scheme.Modules.pullback (Sigma.desc g₀)).obj F, ⊤)) :
    let M := (Scheme.Modules.pullback (Sigma.desc g₀)).obj F
    let j : Y i ⟶ ∐ Y := Sigma.ι Y i
    let q (z : Γ(M, ⊤)) :=
      (componentSectionIso Y g₀ F i).hom
        (M.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op z)
    q (h.appTop.hom r • x) = k.appTop.hom (b.appTop.hom r) • q x := by
  let M := (Scheme.Modules.pullback (Sigma.desc g₀)).obj F
  let j : Y i ⟶ ∐ Y := Sigma.ι Y i
  let O : (∐ Y).Opens := j ''ᵁ ⊤
  let res : Γ(M, ⊤) ⟶ Γ(M, O) := M.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
  let resR : Γ(∐ Y, ⊤) ⟶ Γ(∐ Y, O) := (∐ Y).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
  let e := componentSectionIso Y g₀ F i
  change e.hom (res (h.appTop.hom r • x)) =
    k.appTop.hom (b.appTop.hom r) • e.hom (res x)
  have hring : (j.appIso ⊤).hom (resR (h.appTop.hom r)) =
      k.appTop.hom (b.appTop.hom r) := by
    rw [← open_appTop_eq_restrict j]
    simpa only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] using
      congrArg (fun q : Γ(T, ⊤) ⟶ Γ(Y i, ⊤) ↦ q.hom r) (congrArg Scheme.Hom.appTop hcomm)
  calc
    e.hom (res (h.appTop.hom r • x)) =
        e.hom (resR (h.appTop.hom r) • res x) := by
      congr 1
      exact M.map_smul (homOfLE (le_top : O ≤ ⊤)) (h.appTop.hom r) x
    _ = (j.appIso ⊤).hom (resR (h.appTop.hom r)) • e.hom (res x) :=
      componentSectionIso_smul Y g₀ F i _ _
    _ = k.appTop.hom (b.appTop.hom r) • e.hom (res x) := by rw [hring]

/-- The componentwise restriction map on global sections of a pullback along a morphism out of a
coproduct is bijective. -/
lemma componentSectionMap_bijective {ι : Type u} (Y : ι → Scheme.{u})
    {X : Scheme.{u}} (g₀ : ∀ i, Y i ⟶ X) (F : X.Modules) :
    Function.Bijective (fun (x : Γ((Scheme.Modules.pullback (Sigma.desc g₀)).obj F, ⊤))
      (i : ι) ↦
      (componentSectionIso Y g₀ F i).hom
        (((Scheme.Modules.pullback (Sigma.desc g₀)).obj F).presheaf.map
          (homOfLE (le_top : Sigma.ι Y i ''ᵁ ⊤ ≤ ⊤)).op x)) := by
  exact (Function.Bijective.piMap fun i ↦
    ConcreteCategory.bijective_of_isIso (componentSectionIso Y g₀ F i).hom).comp
    (sigma_sections_bijective Y ((Scheme.Modules.pullback (Sigma.desc g₀)).obj F))

/-- Global sections of the pullback to a finite coproduct are projective over an external base when
the sections on every component are. -/
private theorem projective_sections_sigma
    {ι : Type u} [Finite ι] {X T : Scheme.{u}}
    (Y : ι → Scheme.{u}) (g₀ : ∀ i, Y i ⟶ X)
    (h₀ : ∀ i, Y i ⟶ T) (F : X.Modules)
    (hproj : ∀ i,
      let N := Γ((Scheme.Modules.pullback (g₀ i)).obj F, ⊤)
      letI : Module Γ(T, ⊤) N := Module.compHom N (h₀ i).appTop.hom
      Module.Projective Γ(T, ⊤) N) :
    let g : (∐ Y) ⟶ X := Sigma.desc g₀
    let h : (∐ Y) ⟶ T := Sigma.desc h₀
    let N := Γ((Scheme.Modules.pullback g).obj F, ⊤)
    letI : Module Γ(T, ⊤) N := Module.compHom N h.appTop.hom
    Module.Projective Γ(T, ⊤) N := by
  let h : (∐ Y) ⟶ T := Sigma.desc h₀
  let M := (Scheme.Modules.pullback (Sigma.desc g₀)).obj F
  let P (i : ι) : Type u := Γ((Scheme.Modules.pullback (g₀ i)).obj F, ⊤)
  let : Module Γ(T, ⊤) Γ(M, ⊤) := Module.compHom _ h.appTop.hom
  let (i : ι) : Module Γ(T, ⊤) (P i) := Module.compHom (P i) (h₀ i).appTop.hom
  have (i : ι) : Module.Projective Γ(T, ⊤) (P i) := hproj i
  classical
  let := Fintype.ofFinite ι
  have : Module.Projective Γ(T, ⊤) (∀ i, P i) :=
    .of_equiv' (DFinsupp.linearEquivFunOnFintype (ι := ι) (R := Γ(T, ⊤)) (M := P))
  let q : Γ(M, ⊤) →ₗ[Γ(T, ⊤)] (∀ i, P i) :=
    { toFun z i := (componentSectionIso Y g₀ F i).hom
        (M.presheaf.map (homOfLE (le_top : Sigma.ι Y i ''ᵁ ⊤ ≤ ⊤)).op z)
      map_add' x y := funext fun i ↦ by simp [map_add]
      map_smul' r x := funext fun i ↦ by
        have hi := componentSectionMap_smul Y g₀ F h (h₀ i) (𝟙 T) (by simp [h]) r x
        simp only [Scheme.Hom.id_appTop] at hi
        exact hi }
  exact .of_equiv' (LinearEquiv.ofBijective q (componentSectionMap_bijective Y g₀ F)).symm

/-- Projectivity of the global sections over an external base transports along an isomorphism of
modules on the source. -/
private theorem projective_sections_of_iso_over {Y T : Scheme.{u}}
    (h : Y ⟶ T) {M N : Y.Modules} (e : M ≅ N)
    (hM : letI : Module Γ(T, ⊤) Γ(M, ⊤) :=
      Module.compHom Γ(M, ⊤) h.appTop.hom
      Module.Projective Γ(T, ⊤) Γ(M, ⊤)) :
    letI : Module Γ(T, ⊤) Γ(N, ⊤) :=
      Module.compHom Γ(N, ⊤) h.appTop.hom
    Module.Projective Γ(T, ⊤) Γ(N, ⊤) := by
  let : Module Γ(T, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) h.appTop.hom
  let : Module Γ(T, ⊤) Γ(N, ⊤) := Module.compHom Γ(N, ⊤) h.appTop.hom
  have : Module.Projective Γ(T, ⊤) Γ(M, ⊤) := hM
  let eV := asIso (e.hom.app ⊤)
  let eLin : Γ(M, ⊤) ≃ₗ[Γ(T, ⊤)] Γ(N, ⊤) :=
    { toFun := eV.hom.hom
      invFun := eV.inv.hom
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := map_add eV.hom.hom
      map_smul' := fun r x ↦ Scheme.Modules.Hom.app_smul e.hom (h.appTop.hom r) x }
  exact Module.Projective.of_equiv' eLin

/-- Affine base change of projective global sections: if the global sections of a quasi-coherent
module on an affine scheme over an affine base are projective over the base, the same holds after an
affine base change. -/
private theorem projective_sections_affineBaseChange
    {Y B A : Scheme.{u}} [IsAffine Y] [IsAffine B] [IsAffine A]
    (p : Y ⟶ B) (a : A ⟶ B) (M : Y.Modules) [M.IsQuasicoherent]
    (hproj : let N := Γ(M, ⊤)
      letI : Module Γ(B, ⊤) N := Module.compHom N p.appTop.hom
      Module.Projective Γ(B, ⊤) N) :
    let N := Γ((Scheme.Modules.pullback (pullback.fst p a)).obj M, ⊤)
    letI : Module Γ(A, ⊤) N :=
      Module.compHom N (pullback.snd p a).appTop.hom
    Module.Projective Γ(A, ⊤) N := by
  have : IsAffineHom p := isAffineHom_of_isAffine p
  let pushM := (Scheme.Modules.pushforward p).obj M
  have hloc : Scheme.Modules.IsLocallyProjective pushM := by
    let : Module Γ(B, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) p.appTop.hom
    refine (isLocallyProjective_iff_exists_affineOpen_cover pushM).2
      ⟨PUnit, fun _ ↦ ⊤, TopologicalSpace.IsOpenCover.mk (by simp),
        fun _ ↦ isAffineOpen_top _, fun _ ↦ ?_⟩
    change Module.Projective Γ(B, ⊤) Γ(M, ⊤)
    exact hproj
  exact Scheme.Modules.isLocallyProjective_of_iso
    (DCAG.AlgebraicGeometry.AffineBaseChangeIso.baseChangeIso
      (pullback.fst p a) (pullback.snd p a) p a (IsPullback.of_hasPullback p a)
      inferInstance M inferInstance)
    (pullback_isLocallyProjective a pushM hloc) ⊤ (isAffineOpen_top A)

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
lemma pullback_isQuasicoherent' {X Y : Scheme.{u}} (g : Y ⟶ X)
    (F : X.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pullback g).obj F).IsQuasicoherent :=
  @SheafOfModules.modulePullback_isQuasicoherent _ _ g.toLRSHom.toShHom F
    (show F.IsQuasicoherent from inferInstance)

/-- An étale morphism has discrete fibres: a point of its source is isolated in the fibre through
it, that is, it is the only point of some open subscheme with its image. -/
private theorem etale_fiber_point_isolated {Y S : Scheme.{u}} (q : Y ⟶ S) [Etale q] (y : Y) :
    ∃ O : Y.Opens, y ∈ O ∧ ∀ y' : Y, y' ∈ O → q y' = q y → y' = y := by
  obtain ⟨u, hu, hue⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (q.isDiscrete_preimage_singleton (q y)) y rfl
  exact ⟨⟨u, hu⟩, (hue.ge (Set.mem_singleton y)).1, fun y' hy' hq ↦ hue.le ⟨hy', hq⟩⟩

/-- Open neighbourhoods chosen at every point of a quasi-compact fibre admit a finite subcover. -/
private theorem finite_fibre_subcover {X S : Scheme.{u}} (f : X ⟶ S)
    (s : S) [QuasiCompact f]
    (V : f.fiber s → Set (f.fiber s))
    (hopen : ∀ x, IsOpen (V x)) (hmem : ∀ x, x ∈ V x) :
    ∃ t : Finset (f.fiber s), ⋃ x ∈ t, V x = Set.univ := by
  classical
  have hcover : Set.univ ⊆ ⋃ x, V x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hopen hcover
  exact ⟨t, Set.univ_subset_iff.mp ht⟩

/-- Finitely many elementary étale neighbourhoods of a point are dominated by a single affine
elementary étale neighbourhood: the elementary neighbourhoods of a point form a cofiltered category,
and an affine open around the distinguished point of a dominating neighbourhood is again
elementary. -/
private theorem elementaryNeighborhood_finiteCommonAffineRefinement
    {S : Scheme.{u}} {s : S} {ι : Type*} (t : Finset ι)
    (U : ι → EtaleNeighborhood S s) (hU : ∀ i, (U i).IsElementary) :
    ∃ A : EtaleNeighborhood S s,
      A.IsElementary ∧ IsAffine A.scheme ∧
      ∀ i ∈ t, ∃ a : A.scheme ⟶ (U i).scheme,
        a ≫ (U i).toBase = A.toBase ∧ a A.point = (U i).point := by
  classical
  let E : ι → ElementaryEtaleNeighborhood S s := fun i ↦ ⟨U i, hU i⟩
  have : IsCofiltered (ElementaryEtaleNeighborhood S s) := isCofiltered_of_isFiltered_op _
  obtain ⟨V, hV⟩ := IsCofiltered.inf_objs_exists (t.image E)
  obtain ⟨O, hA, hpoint, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := V.obj.scheme) (x := V.obj.point)
      (U := ⊤) (by simp)
  let A : EtaleNeighborhood S s :=
    { scheme := O
      point := ⟨V.obj.point, hpoint⟩
      toBase := O.ι ≫ V.obj.toBase
      map_point := V.obj.map_point }
  have hAelementary : A.IsElementary := by
    rw [A.isElementary_iff]
    change IsIso ((O.ι ≫ V.obj.toBase).residueFieldMap A.point)
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' ((V.obj.isElementary_iff).mp V.property) inferInstance
  refine ⟨A, hAelementary, hA, fun i hi ↦ ?_⟩
  let b : V.obj ⟶ U i := (hV (Finset.mem_image.mpr ⟨i, hi, rfl⟩)).some.hom
  exact ⟨O.ι ≫ b.hom, by rw [Category.assoc, b.over], b.map_point⟩

/-- At a point of the fibre over `s` at which `F` is flat there is a square of affine elementary
étale neighbourhoods such that the sections of `F` are projective over the base. -/
private theorem exists_pointed_projective_chart {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (s : S) [LocallyOfFinitePresentation f] [F.IsQuasicoherent] [F.IsFinitePresentation]
    (x : f.fiber s) (hs : f (f.fiberι s x) = s)
    (hflat : IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x)) :
    ∃ (V : EtaleNeighborhood S s)
      (U : EtaleNeighborhood X (f.fiberι s x))
      (h : U.scheme ⟶ V.scheme),
      V.IsElementary ∧ U.IsElementary ∧
        (h ≫ V.toBase = U.toBase ≫ f) ∧
        (h U.point = V.point) ∧
        IsAffine U.scheme ∧ IsAffine V.scheme ∧
        (let M := (Scheme.Modules.pullback U.toBase).obj F
         let : Module Γ(V.scheme, ⊤) Γ(M, ⊤) :=
           Module.compHom Γ(M, ⊤) h.appTop.hom
         Module.Projective Γ(V.scheme, ⊤) Γ(M, ⊤)) := by
  have h := exists_elementaryEtaleNeighborhood_projective_sections_of_isFlatOverAt f F _ hflat
  rwa [hs] at h

/-- Finitely many points of the fibre carry pointed charts whose images cover the fibre: at every
point of the fibre Tag 05ID supplies a square of affine elementary étale neighbourhoods with
projective sections, each of those covers a neighbourhood of its point inside the fibre, and the
fibre is quasi-compact. -/
private theorem finite_pointed_projective_charts
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S)
    (hf : FinitePresentation f)
    [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : ∀ x : f.fiber s,
      IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x)) :
    ∃ (t : Finset (f.fiber s))
      (V : t → EtaleNeighborhood S s)
      (Y : t → Scheme.{u})
      (p : ∀ i, Y i ⟶ (V i).scheme)
      (g : ∀ i, Y i ⟶ X),
      (∀ i, (V i).IsElementary ∧ IsAffine (V i).scheme ∧
        IsAffine (Y i) ∧ Etale (g i) ∧
        p i ≫ (V i).toBase = g i ≫ f ∧
        (let M := Γ((Scheme.Modules.pullback (g i)).obj F, ⊤)
         letI : Module Γ((V i).scheme, ⊤) M := Module.compHom M (p i).appTop.hom
         Module.Projective Γ((V i).scheme, ⊤) M)) ∧
      ∀ x : f.fiber s, ∃ i : t, ∃ z : Y i,
        g i z = f.fiberι s x ∧ p i z = (V i).point := by
  classical
  have : LocallyOfFinitePresentation f := hf.1
  have : QuasiCompact f := hf.2.1
  have hs (x : f.fiber s) : f (f.fiberι s x) = s := (f.range_fiberι s).le ⟨x, rfl⟩
  choose V₀ U₀ p₀ h₀ using fun x : f.fiber s ↦
    exists_pointed_projective_chart f F s x (hs x) (hflat x)
  choose O hOmem hOisolated using
    (fun x : f.fiber s ↦ etale_fiber_point_isolated (V₀ x).toBase (V₀ x).point)
  let W (x : f.fiber s) : Set (f.fiber s) :=
    (f.fiberι s) ⁻¹' ((U₀ x).toBase '' ((p₀ x) ⁻¹' (O x : Set (V₀ x).scheme)))
  have hopen (x : f.fiber s) : IsOpen (W x) :=
    ((U₀ x).toBase.isOpenMap _ ((O x).2.preimage (p₀ x).continuous)).preimage
      (f.fiberι s).continuous
  have hmem (x : f.fiber s) : x ∈ W x := by
    refine ⟨(U₀ x).point, ?_, (U₀ x).map_point⟩
    change p₀ x (U₀ x).point ∈ O x
    rw [(h₀ x).2.2.2.1]
    exact hOmem x
  obtain ⟨t, ht⟩ := finite_fibre_subcover f s W hopen hmem
  refine ⟨t, fun i ↦ V₀ i.1, fun i ↦ (U₀ i.1).scheme, fun i ↦ p₀ i.1,
    fun i ↦ (U₀ i.1).toBase, fun i ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hV, -, hc, -, hY, hVaff, hproj⟩ := h₀ i.1
    exact ⟨hV, hVaff, hY, inferInstance, hc, hproj⟩
  · obtain ⟨i, hi, z, hzO, hz⟩ := Set.mem_iUnion₂.mp (ht.ge (Set.mem_univ x))
    refine ⟨⟨i, hi⟩, z, hz, ?_⟩
    apply hOisolated i (p₀ i z) hzO
    have hc := congrArg (fun m : (U₀ i).scheme ⟶ S ↦ m z) (h₀ i).2.2.1
    have hq : (V₀ i).toBase (p₀ i z) = s :=
      (show _ = f ((U₀ i).toBase z) by simpa using hc).trans ((congrArg f hz).trans (hs x))
    exact hq.trans (V₀ i).map_point.symm

/-- Base change of an affine étale chart with projective sections along an étale morphism of affine
bases: the base-changed chart is affine, étale over the target, and its sections are projective over
the new base. -/
private theorem chart_baseChange {Y₀ V A X : Scheme.{u}} [IsAffine Y₀] [IsAffine V]
    [IsAffine A] (p : Y₀ ⟶ V) (a : A ⟶ V) [Etale a] (g₀ : Y₀ ⟶ X) [Etale g₀]
    (F : X.Modules) [F.IsQuasicoherent]
    (hproj : let M := Γ((Scheme.Modules.pullback g₀).obj F, ⊤)
      letI : Module Γ(V, ⊤) M := Module.compHom M p.appTop.hom
      Module.Projective Γ(V, ⊤) M) :
    IsAffine (pullback p a) ∧ Etale (pullback.fst p a ≫ g₀) ∧
      (let N := Γ((Scheme.Modules.pullback (pullback.fst p a ≫ g₀)).obj F, ⊤)
       letI : Module Γ(A, ⊤) N := Module.compHom N (pullback.snd p a).appTop.hom
       Module.Projective Γ(A, ⊤) N) := by
  have hp : IsAffineHom p := isAffineHom_of_isAffine p
  have hM : ((Scheme.Modules.pullback g₀).obj F).IsQuasicoherent :=
    pullback_isQuasicoherent' g₀ F
  refine ⟨isAffine_of_isAffineHom (pullback.snd p a), inferInstance, ?_⟩
  exact projective_sections_of_iso_over (pullback.snd p a)
    ((Scheme.Modules.pullbackComp (pullback.fst p a) g₀).app F)
    (projective_sections_affineBaseChange p a ((Scheme.Modules.pullback g₀).obj F) hproj)

/-- Finitely many affine étale charts over a base with projective sections have as coproduct
such a chart. -/
private theorem sigma_charts {ι : Type u} [Finite ι] {X S A : Scheme.{u}}
    (a : A ⟶ S) (f : X ⟶ S) (F : X.Modules) (Y : ι → Scheme.{u}) (h : ∀ i, Y i ⟶ A)
    (g : ∀ i, Y i ⟶ X) (hc : ∀ i, h i ≫ a = g i ≫ f)
    (H : ∀ i, IsAffine (Y i) ∧ Etale (g i) ∧
      (let N := Γ((Scheme.Modules.pullback (g i)).obj F, ⊤)
       letI : Module Γ(A, ⊤) N := Module.compHom N (h i).appTop.hom
       Module.Projective Γ(A, ⊤) N)) :
    IsAffine (∐ Y) ∧ Etale (Sigma.desc g) ∧ Sigma.desc h ≫ a = Sigma.desc g ≫ f ∧
      (let N := Γ((Scheme.Modules.pullback (Sigma.desc g)).obj F, ⊤)
       letI : Module Γ(A, ⊤) N := Module.compHom N (Sigma.desc h).appTop.hom
       Module.Projective Γ(A, ⊤) N) := by
  have (i : ι) : IsAffine (Y i) := (H i).1
  have (i : ι) : Etale (g i) := (H i).2.1
  have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  exact ⟨inferInstance, IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance,
    Sigma.hom_ext _ _ fun i ↦ by simp [hc i], projective_sections_sigma Y g h F fun i ↦ (H i).2.2⟩

/-- Let `f : X ⟶ S` be of finite presentation and `F` a quasi-coherent module of finite
presentation, flat over `S` at every point of the fibre over `s`. There are an affine elementary
étale neighbourhood `A` of `(S, s)`, an affine scheme `Y` over it and an étale `g : Y ⟶ X` over `S`
such that every point of the fibre is the image of a point of `Y` over the distinguished point of
`A`, and the global sections of `g^*F` are a projective module over those of `A`. -/
@[stacks 05KW]
theorem exists_elementary_pointed_projective_cover
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S)
    (hf : FinitePresentation f)
    [F.IsQuasicoherent] [F.IsFinitePresentation]
    (hflat : ∀ x : f.fiber s,
      IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x)) :
    ∃ (A : EtaleNeighborhood S s) (_ : A.IsElementary)
      (_ : IsAffine A.scheme) (Y : Scheme.{u}) (_ : IsAffine Y)
      (h : Y ⟶ A.scheme) (g : Y ⟶ X),
      Etale g ∧ h ≫ A.toBase = g ≫ f ∧
      (∀ x : f.fiber s, ∃ y : Y, g y = f.fiberι s x ∧ h y = A.point) ∧
      (let N := Γ((Scheme.Modules.pullback g).obj F, ⊤)
       letI : Module Γ(A.scheme, ⊤) N := Module.compHom N h.appTop.hom
       Module.Projective Γ(A.scheme, ⊤) N) := by
  classical
  obtain ⟨t, V, Y₀, p₀, g₀, hlocal, hcov⟩ := finite_pointed_projective_charts f F s hf hflat
  obtain ⟨A, hAe, hAa, hmaps⟩ :=
    elementaryNeighborhood_finiteCommonAffineRefinement (Finset.univ : Finset t) V
      (fun i ↦ (hlocal i).1)
  choose a ha hpa using (fun i : t ↦ hmaps i (Finset.mem_univ i))
  have haEtale (i : t) : Etale (a i) := by
    have : Etale (a i ≫ (V i).toBase) := ha i ▸ A.etale_toBase
    exact Etale.of_comp (a i) (V i).toBase
  have hY₀ (i : t) : IsAffine (Y₀ i) := (hlocal i).2.2.1
  have hVa (i : t) : IsAffine (V i).scheme := (hlocal i).2.1
  have hg₀ (i : t) : Etale (g₀ i) := (hlocal i).2.2.2.1
  let h (i : t) : pullback (p₀ i) (a i) ⟶ A.scheme := pullback.snd (p₀ i) (a i)
  let g (i : t) : pullback (p₀ i) (a i) ⟶ X := pullback.fst (p₀ i) (a i) ≫ g₀ i
  have hc (i : t) : h i ≫ A.toBase = g i ≫ f := by
    rw [Category.assoc, ← (hlocal i).2.2.2.2.1, ← ha i]
    exact (pullback.condition_assoc _).symm
  obtain ⟨hY, hg, hcomm, hproj⟩ := sigma_charts A.toBase f F _ h g hc fun i ↦
    chart_baseChange (p₀ i) (a i) (g₀ i) F (hlocal i).2.2.2.2.2
  refine ⟨A, hAe, hAa, _, hY, Sigma.desc h, Sigma.desc g, hg, hcomm, fun x ↦ ?_, hproj⟩
  obtain ⟨i, z, hgz, hpz⟩ := hcov x
  obtain ⟨w, hwz, hwA⟩ := Scheme.Pullback.exists_preimage_pullback
    z A.point (hpz.trans (hpa i).symm)
  refine ⟨Sigma.ι (fun i ↦ pullback (p₀ i) (a i)) i w, ?_, ?_⟩
  · change (Sigma.ι _ i ≫ Sigma.desc g) w = f.fiberι s x
    rw [Sigma.ι_comp_desc]
    exact (congrArg (g₀ i) hwz).trans hgz
  · change (Sigma.ι _ i ≫ Sigma.desc h) w = A.point
    rw [Sigma.ι_comp_desc]
    exact hwA

end AlgebraicGeometry
