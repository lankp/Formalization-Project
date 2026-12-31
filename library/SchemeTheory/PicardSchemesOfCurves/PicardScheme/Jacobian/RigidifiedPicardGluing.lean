/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/RigidifiedPicardGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.PicardSequenceSplitExact.DescentGluing
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.BaseChange
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Splitting
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Exact
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective

/-!
# Gluing of rigidified Picard classes

Let $f \colon X \to S$ be a morphism of schemes with a section $\sigma$, and suppose that
$\mathcal{O}_T \to \pi_* \mathcal{O}_{X_T}$ is an isomorphism for every $S$-scheme $T$, where
$\pi \colon X_T = X \times_S T \to T$ is the projection. Let $\sigma_T \colon T \to X_T$ be the
section induced by $\sigma$. The Picard classes of $X_T$ whose pullback along $\sigma_T$ is trivial
form a sheaf for the families $U_i \to T$ of $S$-schemes such that the $X_{U_i} \to X_T$ are an fpqc
covering.

## Main definitions

* `DCAG.RigidifiedPicard.bc`: the scheme $X_T$, with `DCAG.RigidifiedPicard.bcMap` and
  `DCAG.RigidifiedPicard.bcProj` for the morphisms $X_T \to X_U$ and $X_T \to T$.
* `DCAG.RigidifiedPicard.bcSection`: the section $\sigma_T$.

## Main results

* `DCAG.RigidifiedPicard.eq_zero_of_section_eq_zero`: a class that is trivial along $\sigma_T$ and
  on all $X_{U_i}$ is zero.
* `DCAG.RigidifiedPicard.exists_glue`: classes on the $X_{U_i}$ that are trivial along the sections
  and agree over common refinements come from a class on $X_T$.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DCAG.Picard
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace DCAG.RigidifiedPicard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### Base change along `S`-schemes -/

/-- The base change `X_T = X ×_S T` of `f` along an `S`-scheme `T`. It is an abbreviation, so that
the results on `pullback` apply. -/
abbrev bc (T : Over S) : Scheme.{u} := pullback f T.hom

/-- The projection `X_T ⟶ T`. It is an abbreviation, so that the results on `pullback.snd` apply. -/
abbrev bcProj (T : Over S) : bc f T ⟶ T.left := pullback.snd f T.hom

/-- The morphism `X_T ⟶ X_U` induced by a morphism of `S`-schemes `T ⟶ U`. -/
def bcMap {T U : Over S} (g : T ⟶ U) : bc f T ⟶ bc f U :=
  pullback.map f T.hom f U.hom (𝟙 _) g.left (𝟙 _) (by simp) (by simp)

/-- The map `X_T ⟶ X_U` commutes with the projections to `X`. -/
@[reassoc (attr := simp)]
theorem bcMap_fst {T U : Over S} (g : T ⟶ U) :
    bcMap f g ≫ pullback.fst f U.hom = pullback.fst f T.hom := by
  simp only [bcMap, pullback.map, pullback.lift_fst, Category.comp_id]

/-- The map `X_T ⟶ X_U` lies over `T ⟶ U`. -/
@[reassoc (attr := simp)]
theorem bcMap_snd {T U : Over S} (g : T ⟶ U) :
    bcMap f g ≫ bcProj f U = bcProj f T ≫ g.left := by
  simp only [bcMap, pullback.map, pullback.lift_snd]

/-- The base change of the identity is the identity. -/
@[simp]
theorem bcMap_id (T : Over S) : bcMap f (𝟙 T) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

/-- The base change of a composite is the composite of the base changes. -/
theorem bcMap_comp {T U V : Over S} (g : T ⟶ U) (h : U ⟶ V) :
    bcMap f (g ≫ h) = bcMap f g ≫ bcMap f h := by
  apply pullback.hom_ext <;> simp

/-- The base change, as a functor from `S`-schemes to schemes. -/
@[simps]
def bcFunctor : Over S ⥤ Scheme.{u} where
  obj T := bc f T
  map g := bcMap f g
  map_id T := bcMap_id f T
  map_comp g h := bcMap_comp f g h

/-- The square of the morphisms `X_U ⟶ X_T` and `U ⟶ T` is cartesian. -/
theorem bcMap_isPullback_proj {U T : Over S} (a : U ⟶ T) :
    IsPullback (bcMap f a) (bcProj f U) (bcProj f T) a.left := by
  refine IsPullback.of_right ?_ (bcMap_snd f a) (IsPullback.of_hasPullback _ _)
  rw [bcMap_fst, Over.w a]
  exact IsPullback.of_hasPullback _ _

/-- The base change of a covering family of `T` is a covering family of `X_T`, for a precoverage
that is stable under base change. -/
theorem bc_mem_of_mem (K : Precoverage Scheme.{u}) [K.IsStableUnderBaseChange] {T : Over S}
    {ι : Type*} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (hg : Presieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈ K T.left) :
    Presieve.ofArrows (fun i ↦ bc f (U i)) (fun i ↦ bcMap f (g i)) ∈ K (bc f T) :=
  Precoverage.mem_coverings_of_isPullback (fun i ↦ (g i).left) hg (bcProj f T)
    (fun i ↦ bcMap f (g i)) (fun i ↦ bcProj f (U i)) (fun i ↦ bcMap_isPullback_proj f (g i))

/-! ### Fibre products -/

/-- The fibre product of two morphisms of `S`-schemes. -/
private def overChosenPullback {U V T : Over S} (a : U ⟶ T) (b : V ⟶ T) : ChosenPullback a b :=
  let p : Over.mk (pullback.fst a.left b.left ≫ U.hom) ⟶ U := Over.homMk (pullback.fst _ _)
  let q : Over.mk (pullback.fst a.left b.left ≫ U.hom) ⟶ V := Over.homMk (pullback.snd _ _) (by
    change pullback.snd a.left b.left ≫ V.hom = pullback.fst a.left b.left ≫ U.hom
    rw [← Over.w a, ← Over.w b, ← Category.assoc, ← Category.assoc, pullback.condition])
  have h : p ≫ a = q ≫ b := Over.OverMorphism.ext pullback.condition
  { pullback := Over.mk (pullback.fst a.left b.left ≫ U.hom)
    p₁ := p
    p₂ := q
    condition := h
    isLimit := (IsPullback.of_map (Over.forget S) h (IsPullback.of_hasPullback _ _)).isLimit }

/-- The base change of the fibre product of two morphisms of `S`-schemes is the fibre product of the
base changes. -/
private theorem isPullback_bcMap_overChosenPullback {U V T : Over S} (a : U ⟶ T) (b : V ⟶ T) :
    IsPullback (bcMap f (overChosenPullback a b).p₁) (bcMap f (overChosenPullback a b).p₂)
      (bcMap f a) (bcMap f b) := by
  refine DCAG.Limits.isPullback_of_isPullback_vert (bcMap_isPullback_proj f _)
    (bcMap_isPullback_proj f _) (bcMap_isPullback_proj f a) (bcMap_isPullback_proj f b)
    (IsPullback.of_hasPullback a.left b.left) ?_
  rw [← bcMap_comp, ← bcMap_comp, (overChosenPullback a b).condition]

/-- The fibre product of three morphisms of `S`-schemes. -/
private def overChosenPullback₃ {U V W T : Over S} (a : U ⟶ T) (b : V ⟶ T) (c : W ⟶ T) :
    ChosenPullback₃ (overChosenPullback a b) (overChosenPullback b c) (overChosenPullback a c) :=
  DCAG.Limits.chosenPullback₃OfChosenPullback _ _ _
    (overChosenPullback (overChosenPullback a b).p₂ (overChosenPullback b c).p₁)

/-- The base change to `X` of a family of `S`-schemes over `T`, as a family over `X_T`. -/
private def bcHypercover {T : Over S} {ι : Type (u + 1)} {U : ι → Over S} (g : ∀ i, U i ⟶ T) :
    PreZeroHypercover.{u + 1} (bc f T) where
  I₀ := ι
  X i := bc f (U i)
  f i := bcMap f (g i)

/-! ### The induced sections -/

variable (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)

/-- The section `σ_T : T ⟶ X_T` induced by the section `σ`. -/
def bcSection (T : Over S) : T.left ⟶ bc f T :=
  pullback.lift (T.hom ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- The induced section `σ_T` is a section of the projection `X_T ⟶ T`. -/
@[reassoc (attr := simp)]
theorem bcSection_comp_snd (T : Over S) : bcSection f σ hσ T ≫ bcProj f T = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The composite of `σ_T` with the projection `X_T ⟶ X` is `T ⟶ S ⟶ X`. -/
@[reassoc (attr := simp)]
theorem bcSection_comp_fst (T : Over S) :
    bcSection f σ hσ T ≫ pullback.fst f T.hom = T.hom ≫ σ :=
  pullback.lift_fst _ _ _

/-- The induced sections are compatible with the transition maps of the base changes. -/
theorem bcSection_comp_bcMap {T U : Over S} (g : T ⟶ U) :
    bcSection f σ hσ T ≫ bcMap f g = g.left ≫ bcSection f σ hσ U := by
  apply pullback.hom_ext
  · simp [Over.w_assoc g]
  · simp

/-- The induced sections, as a natural transformation from the forgetful functor to the base
change functor. -/
@[simps]
def bcSectionNatTrans : Over.forget S ⟶ bcFunctor f where
  app T := bcSection f σ hσ T
  naturality _ _ g := (bcSection_comp_bcMap f σ hσ g).symm

/-- The pullback along `σ_T` is a left inverse of the pullback along the projection. -/
theorem schemePullbackClass_bcSection_bcProj (T : Over S) (x : DCAG.Picard.ofScheme T.left) :
    DCAG.Picard.schemePullbackClass (bcSection f σ hσ T)
      (DCAG.Picard.schemePullbackClass (bcProj f T) x) = x := by
  rw [DCAG.Picard.schemePullbackClass_comp, bcSection_comp_snd,
    DCAG.Picard.schemePullbackClass_id]

/-- The pullback along the induced sections commutes with base change. -/
theorem schemePullbackClass_bcSection_natural {T U : Over S} (g : T ⟶ U)
    (x : DCAG.Picard.ofScheme (bc f U)) :
    DCAG.Picard.schemePullbackClass (bcSection f σ hσ T)
        (DCAG.Picard.schemePullbackClass (bcMap f g) x) =
      DCAG.Picard.schemePullbackClass g.left
        (DCAG.Picard.schemePullbackClass (bcSection f σ hσ U) x) := by
  rw [DCAG.Picard.schemePullbackClass_comp, DCAG.Picard.schemePullbackClass_comp,
    bcSection_comp_bcMap]

/-- The pullback along the projections commutes with base change. -/
theorem schemePullbackClass_bcProj_natural {T U : Over S} (g : T ⟶ U)
    (x : DCAG.Picard.ofScheme U.left) :
    DCAG.Picard.schemePullbackClass (bcMap f g)
        (DCAG.Picard.schemePullbackClass (bcProj f U) x) =
      DCAG.Picard.schemePullbackClass (bcProj f T)
        (DCAG.Picard.schemePullbackClass g.left x) := by
  rw [DCAG.Picard.schemePullbackClass_comp, DCAG.Picard.schemePullbackClass_comp,
    bcMap_snd]

/-! ### Homomorphisms with a given restriction along the sections -/

/-- The pullback of modules along `g`. -/
local notation "pb(" g ")" =>
  Functor.obj (Cat.Hom.toFunctor (modulePullbackPseudofunctor.map
    (Quiver.Hom.toLoc (Quiver.Hom.op g))))

/-- The module of a Picard class `x` of a scheme `Y`. -/
local notation "rep(" Y ", " x ")" =>
  ObjectProperty.FullSubcategory.obj (picardRepresentative
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace Y)) x)

/-- For morphisms `W ⟶ U ⟶ T` the composite `W ⟶ U ⟶ X_U ⟶ X_T` is `W ⟶ X_W ⟶ X_T`. -/
private theorem comp_bcSection_comp_bcMap {T U W : Over S} (g : U ⟶ T) (b : W ⟶ U) (k : W ⟶ T)
    (hk : b ≫ g = k) :
    b.left ≫ bcSection f σ hσ U ≫ bcMap f g = bcSection f σ hσ W ≫ bcMap f k := by
  subst hk
  rw [← Category.assoc, ← bcSection_comp_bcMap f σ hσ b, Category.assoc, ← bcMap_comp]

/-- The restriction to `U` of a homomorphism between the pullbacks to `T` of two modules on `X_T`,
for a morphism `U ⟶ T`. -/
private def sectionRestrict {T : Over S} {L M : (bc f T).Modules}
    (β : pb(bcSection f σ hσ T) L ⟶ pb(bcSection f σ hσ T) M) {U : Over S} (g : U ⟶ T) :
    pb(bcSection f σ hσ U ≫ bcMap f g) L ⟶ pb(bcSection f σ hσ U ≫ bcMap f g) M :=
  pullHom β g.left _ _ (bcSection_comp_bcMap f σ hσ g).symm (bcSection_comp_bcMap f σ hσ g).symm

/-- Restricting to `U` and then to `W` is restricting to `W`. -/
private theorem pullHom_sectionRestrict {T : Over S} {L M : (bc f T).Modules}
    (β : pb(bcSection f σ hσ T) L ⟶ pb(bcSection f σ hσ T) M) {U W : Over S} (g : U ⟶ T)
    (b : W ⟶ U) (k : W ⟶ T) (hk : b ≫ g = k) :
    pullHom (sectionRestrict f σ hσ β g) b.left _ _ (comp_bcSection_comp_bcMap f σ hσ g b k hk)
        (comp_bcSection_comp_bcMap f σ hσ g b k hk) = sectionRestrict f σ hσ β k := by
  subst hk
  exact pullHom_pullHom_of_eq β g.left _ _ _ _ b.left (b ≫ g).left rfl _ _ _ _ _ _

/-- For morphisms `W ⟶ U ⟶ T`: if a homomorphism over `X_U` restricts along the section to the
restriction of `β`, so does its pullback to `X_W`. -/
private theorem pullHom_pullHom_bcMap {T : Over S} {L M : (bc f T).Modules}
    (β : pb(bcSection f σ hσ T) L ⟶ pb(bcSection f σ hσ T) M) {U W : Over S} (g : U ⟶ T)
    (b : W ⟶ U) (k : W ⟶ T) (hk : b ≫ g = k) (hbg : bcMap f b ≫ bcMap f g = bcMap f k)
    (φ : pb(bcMap f g) L ⟶ pb(bcMap f g) M)
    (h : pullHom φ (bcSection f σ hσ U) _ _ rfl rfl = sectionRestrict f σ hσ β g) :
    pullHom (pullHom φ (bcMap f b) _ _ hbg hbg) (bcSection f σ hσ W) _ _ rfl rfl =
      sectionRestrict f σ hσ β k := by
  have hs := bcSection_comp_bcMap f σ hσ b
  have p₂ := comp_bcSection_comp_bcMap f σ hσ g b k hk
  have p₁ := (Category.assoc _ _ _).trans p₂
  rw [pullHom_pullHom_of_eq φ (bcMap f b) _ _ hbg hbg (bcSection f σ hσ W) _ hs _ _ rfl rfl p₁ p₁,
    ← pullHom_pullHom_of_eq φ (bcSection f σ hσ U) _ _ rfl rfl b.left _ rfl _ _ p₂ p₂ p₁ p₁, h]
  exact pullHom_sectionRestrict f σ hσ β g b k hk

section Isomorphisms

variable (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)

/-- Let `L` be invertible. Endomorphisms of its pullback to `X_U` that restrict to the identity
along the section are the identity. -/
private theorem comp_eq_id {Z : Scheme.{u}} {L M : Z.Modules}
    (hL : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L) {U : Over S}
    (hU : IsIso (bcProj f U).toLRSHom.toHom.c) (p : bc f U ⟶ Z) (a : pb(p) L ⟶ pb(p) M)
    (b : pb(p) M ⟶ pb(p) L)
    (h : pullHom a (bcSection f σ hσ U) _ _ rfl rfl ≫ pullHom b (bcSection f σ hσ U) _ _ rfl rfl =
      𝟙 (pb(bcSection f σ hσ U ≫ p) L)) : a ≫ b = 𝟙 _ := by
  refine (bijective_pullHom_section' p p (bcProj f U) (bcSection f σ hσ U)
    (bcSection_comp_snd f σ hσ U) hU L L hL hL (Iso.refl _) _ _ rfl rfl).injective ?_
  rw [pullHom_comp' a b _ _ _ _ rfl rfl rfl, h]
  exact (pullHom_id' ..).symm

include hOiso in
/-- Let `L` and `M` be invertible modules on `X_T` with isomorphic pullbacks to `X_U`. Every
isomorphism between their pullbacks to `T` is, after restriction to `U`, the restriction along the
section of an isomorphism between their pullbacks to `X_U`. -/
private theorem exists_iso_pullHom_hom_eq {T : Over S} {L M : (bc f T).Modules}
    (hL : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 L)
    (hM : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 M)
    (β : pb(bcSection f σ hσ T) L ≅ pb(bcSection f σ hσ T) M) {U : Over S} (g : U ⟶ T)
    (e : pb(bcMap f g) L ≅ pb(bcMap f g) M) :
    ∃ ψ : pb(bcMap f g) L ≅ pb(bcMap f g) M,
      pullHom ψ.hom (bcSection f σ hσ U) _ _ rfl rfl = sectionRestrict f σ hσ β.hom g := by
  have hs := bcSection_comp_snd f σ hσ U
  obtain ⟨a, ha⟩ := (bijective_pullHom_section' _ _ _ _ hs (hOiso U) L M hL hM e _ _ rfl
    rfl).surjective (sectionRestrict f σ hσ β.hom g)
  obtain ⟨b, hb⟩ := (bijective_pullHom_section' _ _ _ _ hs (hOiso U) M L hM hL e.symm _ _ rfl
    rfl).surjective (sectionRestrict f σ hσ β.inv g)
  dsimp only at ha hb
  refine ⟨⟨a, b, comp_eq_id f σ hσ hL (hOiso U) _ a b ?_,
    comp_eq_id f σ hσ hM (hOiso U) _ b a ?_⟩, ha⟩
  · exact (congrArg₂ _ ha hb).trans (pullHom_hom_comp_pullHom_inv β _ _ _ _ _)
  · exact (congrArg₂ _ hb ha).trans (pullHom_inv_comp_pullHom_hom β _ _ _ _ _)

include hOiso in
/-- For morphisms `U₁ ⟶ T` and `U₂ ⟶ T`: two homomorphisms over `X_{U₁}` and `X_{U₂}` that restrict
along the sections to the restrictions of the same `β` have the same pullback to `X_W` for every
`W` over `U₁` and `U₂`. -/
private theorem pullHom_bcMap_eq {T : Over S} {L M : (bc f T).Modules}
    (hL : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 L)
    (hM : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 M)
    (β : pb(bcSection f σ hσ T) L ⟶ pb(bcSection f σ hσ T) M)
    {U₁ U₂ W : Over S} (g₁ : U₁ ⟶ T) (g₂ : U₂ ⟶ T) (b₁ : W ⟶ U₁) (b₂ : W ⟶ U₂)
    (k : W ⟶ T) (h₁ : b₁ ≫ g₁ = k) (h₂ : b₂ ≫ g₂ = k)
    (hb₁ : bcMap f b₁ ≫ bcMap f g₁ = bcMap f k) (hb₂ : bcMap f b₂ ≫ bcMap f g₂ = bcMap f k)
    (φ₁ : pb(bcMap f g₁) L ⟶ pb(bcMap f g₁) M) (φ₂ : pb(bcMap f g₂) L ⟶ pb(bcMap f g₂) M)
    (hφ₁ : pullHom φ₁ (bcSection f σ hσ U₁) _ _ rfl rfl = sectionRestrict f σ hσ β g₁)
    (hφ₂ : pullHom φ₂ (bcSection f σ hσ U₂) _ _ rfl rfl = sectionRestrict f σ hσ β g₂)
    (e : pb(bcMap f k) L ≅ pb(bcMap f k) M) :
    pullHom φ₁ (bcMap f b₁) _ _ hb₁ hb₁ = pullHom φ₂ (bcMap f b₂) _ _ hb₂ hb₂ := by
  refine (bijective_pullHom_section' (bcMap f k) (bcMap f k) (bcProj f W) (bcSection f σ hσ W)
    (bcSection_comp_snd f σ hσ W) (hOiso W) L M hL hM e _ _ rfl rfl).injective ?_
  exact (pullHom_pullHom_bcMap f σ hσ β g₁ b₁ k h₁ hb₁ φ₁ hφ₁).trans
    (pullHom_pullHom_bcMap f σ hσ β g₂ b₂ k h₂ hb₂ φ₂ hφ₂).symm

include hOiso in
/-- Homomorphisms over the base changes to the members `U i` of a family over `T` that restrict
along the sections to the restrictions of the same `β` agree on every scheme over two of them. -/
private theorem pullHom_eq_of_pullHom_section_eq {T : Over S} {L M : (bc f T).Modules}
    (hL : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 L)
    (hM : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 M)
    (β : pb(bcSection f σ hσ T) L ⟶ pb(bcSection f σ hσ T) M)
    {ι : Type*} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (ψ : ∀ i, pb(bcMap f (g i)) L ⟶ pb(bcMap f (g i)) M)
    (hψ : ∀ i, pullHom (ψ i) (bcSection f σ hσ (U i)) _ _ rfl rfl = sectionRestrict f σ hσ β (g i))
    (e : ∀ (V : Over S) (i : ι) (b : V ⟶ U i),
      Nonempty (pb(bcMap f (b ≫ g i)) L ≅ pb(bcMap f (b ≫ g i)) M))
    ⦃Y : Scheme.{u}⦄ (q : Y ⟶ bc f T) ⦃i j : ι⦄ (a : Y ⟶ bc f (U i)) (b : Y ⟶ bc f (U j))
    (ha : a ≫ bcMap f (g i) = q) (hb : b ≫ bcMap f (g j) = q) :
    pullHom (ψ i) a q q ha ha = pullHom (ψ j) b q q hb hb := by
  let c := overChosenPullback (g i) (g j)
  have hc := isPullback_bcMap_overChosenPullback f (g i) (g j)
  have h₁ : bcMap f c.p₁ ≫ bcMap f (g i) = bcMap f (c.p₁ ≫ g i) := (bcMap_comp f _ _).symm
  have h₂ : bcMap f c.p₂ ≫ bcMap f (g j) = bcMap f (c.p₁ ≫ g i) := hc.w.symm.trans h₁
  have hq : hc.lift a b (ha.trans hb.symm) ≫ bcMap f (c.p₁ ≫ g i) = q := by
    rw [← h₁, ← Category.assoc, hc.lift_fst, ha]
  rw [← pullHom_pullHom_of_eq (ψ i) (bcMap f c.p₁) _ _ h₁ h₁ (hc.lift a b (ha.trans hb.symm)) a
      (hc.lift_fst _ _ _) q q hq hq ha ha,
    ← pullHom_pullHom_of_eq (ψ j) (bcMap f c.p₂) _ _ h₂ h₂ (hc.lift a b (ha.trans hb.symm)) b
      (hc.lift_snd _ _ _) q q hq hq hb hb,
    pullHom_bcMap_eq f σ hσ hOiso hL hM β (g i) (g j) c.p₁ c.p₂ _ rfl c.condition.symm h₁ h₂ (ψ i)
      (ψ j) (hψ i) (hψ j) (e _ i c.p₁).some]

end Isomorphisms

/-! ### Separatedness -/

/-- **A Picard class of `X_T` is zero if its pullback along `σ_T` is zero and it is zero on
`X_{U i}` for a family `U i ⟶ T` whose base change to `X` is an fpqc covering of `X_T`.** -/
theorem eq_zero_of_section_eq_zero
    (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)
    {T : Over S} {ι : Type*} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (hfpqc : Presieve.ofArrows (fun i ↦ bc f (U i)) (fun i ↦ bcMap f (g i)) ∈
      Scheme.fpqcPrecoverage.{u} (bc f T))
    (c : ofScheme (bc f T)) (hc : schemePullbackClass (bcSection f σ hσ T) c = 0)
    (hloc : ∀ i, schemePullbackClass (bcMap f (g i)) c = 0) : c = 0 := by
  have hL := (picardRepresentative (bc f T).toRingedSpace c).property
  have hO := DCAG.SheafOfModules.isInvertible_unit (bc f T).presheaf (bc f T).ringCatSheaf.2
  obtain ⟨β⟩ := nonempty_pullHomIso_of_schemePullbackClass_eq_zero (bcSection f σ hσ T) c hc
  have e (V : Over S) (i : ι) (b : V ⟶ U i) :=
    nonempty_pullHomIso_of_schemePullbackClass_eq_zero (bcMap f (b ≫ g i)) c <| by
      rw [bcMap_comp, ← schemePullbackClass_comp, hloc i]
      exact map_zero (schemePullbackClassHom (bcMap f b))
  choose ψ hψ using fun i ↦ exists_iso_pullHom_hom_eq f σ hσ hOiso hL hO β (g i)
    (nonempty_pullHomIso_of_schemePullbackClass_eq_zero _ c (hloc i)).some
  have hLq := isQuasicoherent_of_isInvertible _ hL
  have hOq := isQuasicoherent_of_isInvertible _ hO
  exact (eq_zero_iff_nonempty_iso_unit c).2 <|
    nonempty_iso_of_pullHom_hom_eq (fun i ↦ bcMap f (g i))
      (bijective_toDescentData_map_of_fpqc _ hfpqc _ _ hLq hOq)
      (bijective_toDescentData_map_of_fpqc _ hfpqc _ _ hOq hLq)
      (bijective_toDescentData_map_of_fpqc _ hfpqc _ _ hLq hLq)
      (bijective_toDescentData_map_of_fpqc _ hfpqc _ _ hOq hOq) ψ
      (pullHom_eq_of_pullHom_section_eq f σ hσ hOiso hL hO β.hom g (fun i ↦ (ψ i).hom) hψ e)

/-- Two Picard classes of `X_T` with the same pullback along `σ_T` are equal if they agree on
`X_{U i}` for a family `U i ⟶ T` whose base change to `X` is an fpqc covering of `X_T`. -/
theorem eq_of_section_eq
    (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)
    {T : Over S} {ι : Type*} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (hfpqc : Presieve.ofArrows (fun i ↦ bc f (U i)) (fun i ↦ bcMap f (g i)) ∈
      Scheme.fpqcPrecoverage.{u} (bc f T))
    (c c' : ofScheme (bc f T))
    (hc : schemePullbackClass (bcSection f σ hσ T) c =
      schemePullbackClass (bcSection f σ hσ T) c')
    (hloc : ∀ i, schemePullbackClass (bcMap f (g i)) c = schemePullbackClass (bcMap f (g i)) c') :
    c = c' := by
  have h {Y : Scheme.{u}} (p : Y ⟶ bc f T)
      (e : schemePullbackClass p c = schemePullbackClass p c') :
      schemePullbackClass p (c - c') = 0 :=
    (map_sub (schemePullbackClassHom p) c c').trans (sub_eq_zero.2 e)
  exact sub_eq_zero.1 (eq_zero_of_section_eq_zero f σ hσ hOiso g hfpqc _ (h _ hc)
    fun i ↦ h _ (hloc i))

/-! ### Gluing -/

/-- If the pullback of a Picard class along `p : Y ⟶ Z` is zero, its module pulls back to the
structure sheaf, here written as the pullback of the structure sheaf along any `q : Y ⟶ W`. -/
private theorem nonempty_iso_pullback_unit {Y Z W : Scheme.{u}} (p : Y ⟶ Z) (q : Y ⟶ W)
    (x : ofScheme Z) (hx : schemePullbackClass p x = 0) :
    Nonempty (pb(p) rep(Z, x) ≅ pb(q) (SheafOfModules.unit W.ringCatSheaf)) :=
  ((schemePullbackClass_eq_zero_iff_nonempty_iso_unit p x).1 hx).map
    fun e ↦ e ≪≫ (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso q).symm

/-- The modules of two Picard classes with the same pullback have isomorphic pullbacks. -/
private theorem nonempty_iso_pullback_picardRepresentative {Y Z₁ Z₂ : Scheme.{u}} (p : Y ⟶ Z₁)
    (q : Y ⟶ Z₂) (x : ofScheme Z₁) (y : ofScheme Z₂)
    (h : schemePullbackClass p x = schemePullbackClass q y) :
    Nonempty (pb(p) rep(Z₁, x) ≅ pb(q) rep(Z₂, y)) := by
  have hx := (picardRepresentative Z₁.toRingedSpace x).property
  have hy := (picardRepresentative Z₂.toRingedSpace y).property
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _
    (DCAG.RingedSpace.modulePullback_isInvertible_of p.toLRSHom.toShHom _ hx)
    (DCAG.RingedSpace.modulePullback_isInvertible_of q.toLRSHom.toShHom _ hy)).1 ?_
  refine ((pullbackClass_classOf p.toLRSHom.toShHom _ hx).symm.trans ?_).trans
    (pullbackClass_classOf q.toLRSHom.toShHom _ hy)
  rw [classOf_picardRepresentative, classOf_picardRepresentative]
  exact h

section Gluing

variable (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)
  {T : Over S} {ι : Type (u + 1)} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
  (x : ∀ i, ofScheme (bc f (U i)))
  (hx0 : ∀ i, schemePullbackClass (bcSection f σ hσ (U i)) (x i) = 0)
  (hagree : ∀ (V : Over S) (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j), a ≫ g i = b ≫ g j →
    schemePullbackClass (bcMap f a) (x i) = schemePullbackClass (bcMap f b) (x j))

include hOiso hagree in
/-- Restricting homomorphisms between the modules of `x i` and `x j` over `X_V` along the section
is bijective. -/
private theorem bijective_pullHom_bcSection {V : Over S} (q : V ⟶ T) {i j : ι} (a : V ⟶ U i)
    (b : V ⟶ U j) (ha : a ≫ g i = q) (hb : b ≫ g j = q) :
    Function.Bijective fun φ :
        pb(bcMap f a) rep(bc f (U i), x i) ⟶ pb(bcMap f b) rep(bc f (U j), x j) ↦
      pullHom φ (bcSection f σ hσ V) (bcSection f σ hσ V ≫ bcMap f a)
        (bcSection f σ hσ V ≫ bcMap f b) rfl rfl :=
  bijective_pullHom_section' (bcMap f a) (bcMap f b) (bcProj f V) (bcSection f σ hσ V)
    (bcSection_comp_snd f σ hσ V) (hOiso V) _ _
    (picardRepresentative (bc f (U i)).toRingedSpace (x i)).property
    (picardRepresentative (bc f (U j)).toRingedSpace (x j)).property
    (nonempty_iso_pullback_picardRepresentative _ _ _ _
      (hagree V i j a b (ha.trans hb.symm))).some _ _ rfl rfl

/-- The isomorphism from the module of `x i` over `X_V` to that of `x j` that is compatible with
the trivializations along the section. -/
private def gluingHom {V : Over S} (q : V ⟶ T) {i j : ι} (a : V ⟶ U i) (b : V ⟶ U j)
    (ha : a ≫ g i = q) (hb : b ≫ g j = q) :
    pb(bcMap f a) rep(bc f (U i), x i) ⟶ pb(bcMap f b) rep(bc f (U j), x j) :=
  normalizedHom (F := modulePullbackPseudofunctor) (Over.forget S) (bcFunctor f)
    (bcSectionNatTrans f σ hσ) g (fun i ↦ rep(bc f (U i), x i))
    (SheafOfModules.unit T.left.ringCatSheaf)
    (fun i ↦ (nonempty_iso_pullback_unit (bcSection f σ hσ (U i)) (g i).left (x i) (hx0 i)).some)
    (fun q _ _ a b ha hb ↦ bijective_pullHom_bcSection f σ hσ hOiso g x hagree q a b ha hb)
    q a b ha hb

include hx0 hOiso hagree in
/-- The modules of the classes `x i` are the components of a quasi-coherent descent datum. -/
private theorem exists_quasicoherentDescentData :
    ∃ D : QuasicoherentDescentData (bcHypercover f g).f,
      ∀ i, Nonempty (D.component i ≅ rep(bc f (U i), x i)) := by
  let c (i j : ι) := overChosenPullback (g i) (g j)
  let c₃ (i j k : ι) := overChosenPullback₃ (g i) (g j) (g k)
  have h (i j : ι) := isPullback_bcMap_overChosenPullback f (g i) (g j)
  have h₃ (i j k : ι) := isPullback_bcMap_overChosenPullback f (c i j).p₂ (c j k).p₁
  let D := diagramDescentData (F := modulePullbackPseudofunctor) (bcFunctor f) c c₃ h h₃
    (fun i ↦ rep(bc f (U i), x i))
    (fun q _ _ a b ha hb ↦ gluingHom f σ hσ hOiso g x hx0 hagree q a b ha hb)
    (fun q _ a ha ↦ normalizedHom_self _ _ _ _ _ _ _ _ q a ha)
    (fun q _ _ _ a b c ha hb hc ↦ normalizedHom_comp _ _ _ _ _ _ _ _ q a b c ha hb hc)
    (fun r q _ _ a b ha hb ↦ normalizedHom_pull _ _ _ _ _ _ _ _ r q a b ha hb)
  exact ⟨⟨(DescentData'.toDescentDataFunctor modulePullbackPseudofunctor
      (fun i j ↦ mapChosenPullback (bcFunctor f) (c i j) (h i j))
      (mapChosenPullback₃ (bcFunctor f) c c₃ h h₃)).obj D,
    fun i ↦ isQuasicoherent_of_isInvertible _
      (picardRepresentative (bc f (U i)).toRingedSpace (x i)).property⟩, fun i ↦ ⟨Iso.refl _⟩⟩

end Gluing

/-- **Gluing of Picard classes.** Let `U i ⟶ T` be a family whose base change to `X` is an fpqc
covering of `X_T`. Picard classes on the `X_{U i}` that are trivial along the sections and agree
over common refinements come from a Picard class of `X_T`. -/
theorem exists_glue
    (hOiso : ∀ U : Over S, IsIso (bcProj f U).toLRSHom.toHom.c)
    {T : Over S} {ι : Type (u + 1)} {U : ι → Over S} (g : ∀ i, U i ⟶ T)
    (hfpqc : Presieve.ofArrows (fun i ↦ bc f (U i)) (fun i ↦ bcMap f (g i)) ∈
      Scheme.fpqcPrecoverage.{u} (bc f T))
    (x : ∀ i, ofScheme (bc f (U i)))
    (hx0 : ∀ i, schemePullbackClass (bcSection f σ hσ (U i)) (x i) = 0)
    (hagree : ∀ (V : Over S) (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j), a ≫ g i = b ≫ g j →
      schemePullbackClass (bcMap f a) (x i) = schemePullbackClass (bcMap f b) (x j)) :
    ∃ c : ofScheme (bc f T), ∀ i, schemePullbackClass (bcMap f (g i)) c = x i := by
  obtain ⟨D, hD⟩ := exists_quasicoherentDescentData f σ hσ hOiso g x hx0 hagree
  obtain ⟨M, hMq, hM⟩ := exists_isQuasicoherent_nonempty_iso_component (bcHypercover f g) hfpqc D
  have hMi : DCAG.SheafOfModules.IsInvertible (bc f T).presheaf (bc f T).ringCatSheaf.2 M :=
    isInvertible_of_pullback_fpqcCover M hMq ⟨bcHypercover f g, hfpqc⟩ fun i ↦
      isInvertible_of_iso ((hM i).some.trans (hD i).some).symm
        (picardRepresentative (bc f (U i)).toRingedSpace (x i)).property
  exact ⟨DCAG.SheafOfModules.picardClass _ _ M hMi, fun i ↦
    (pullbackClass_classOf (bcMap f (g i)).toLRSHom.toShHom M hMi).trans <|
      ((DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
        ⟨(hM i).some.trans (hD i).some⟩).trans
        (classOf_picardRepresentative (bc f (U i)).toRingedSpace (x i))⟩

end DCAG.RigidifiedPicard

end
