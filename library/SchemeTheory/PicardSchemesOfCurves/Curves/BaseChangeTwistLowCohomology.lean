/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/BaseChangeTwistLowCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleUnit
public import SchemeTheory.AlgebraicCurves.NodalSingularitiesCharacterization
public import SchemeTheory.AlgebraicCurves.PrescribedLowCohomologyBaseChange
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjSectionsUniqueness
public import SchemeTheory.Divisors.IdealSheafPullbackComap
public import SchemeTheory.MorphismsOfSchemes.Open.OverField
public import SchemeTheory.MorphismsOfSchemes.Proper.LocallyProjective
public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Surjective
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict
public import SchemeTheory.Schemes.ResidueFieldEvaluation
public import SchemeTheory.Varieties.SmoothOverField.DenseSeparableClosedPoints
import SchemeTheory.Descent.LocalProperties.Regular
import SchemeTheory.Descent.SchemeProperty.Regular
import SchemeTheory.Varieties.Smooth.Regular

/-!
# Twisting an invertible sheaf on a base-changed curve to prescribed low cohomology

Let $k$ be a separably closed field, $X$ a smooth proper curve over $k$, $K/k$ a field extension
and $p \colon X' \to X$ the base change to $K$.  Every invertible sheaf $\mathcal{L}$ on $X'$ has
a twist $\mathcal{L} \otimes p^*\mathcal{L}_0$ with $\dim_K H^0 = 1$ and $H^1 = 0$.  A power of an
ample sheaf on $X$ gives a twist with $H^1 = 0$ and $H^0 \neq 0$.  Twisting by the ideal sheaf of
a rational point of $X$ at which a chosen section does not vanish lowers $\dim_K H^0$ by one and
keeps $H^1 = 0$.

## Main results

* `AlgebraicGeometry.exists_isClosed_bijective_residueField_of_isSepClosed`: rational closed
  points are dense on a smooth scheme over a separably closed field.
* `AlgebraicGeometry.exists_hasPrescribedLowCohomology_baseChangeTwist`: the twist of an
  invertible sheaf, for $X$ proper.
* `AlgebraicGeometry.exists_invertible_baseChangeTwist_finrank_eq_one_of_isSepClosed`: the same
  for $X$ projective, with both dimensions.

## References

* [Stacks Project, Tag 0B9Y](https://stacks.math.columbia.edu/tag/0B9Y)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
* [Stacks Project, Tag 0B5T](https://stacks.math.columbia.edu/tag/0B5T)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 056U](https://stacks.math.columbia.edu/tag/056U)
* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 0383](https://stacks.math.columbia.edu/tag/0383)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction MonoidalCategory

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory

universe u

namespace AlgebraicGeometry

/-! ### The start of the induction -/

/-- An invertible module on a nonempty scheme is not zero. -/
private theorem not_isZero_of_isInvertibleModule {X : Scheme.{u}} [Nonempty X] (M : X.Modules)
    [hM : DCAG.Ample.IsInvertibleModule X M] : ¬ IsZero M := by
  intro h
  obtain ⟨V, hV, htriv⟩ := DCAG.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.2 M
  let x : X := Classical.arbitrary X
  obtain ⟨y, hxy⟩ := TopologicalSpace.Opens.mem_iSup.1 (hV ▸ trivial : x ∈ ⨆ y, V y)
  obtain ⟨t⟩ := htriv y
  have : Subsingleton (M.val.obj (op (V y))) := ModuleCat.subsingleton_of_isZero
    ((SheafOfModules.evaluation X.ringCatSheaf (op (V y))).map_isZero h)
  have : Subsingleton (X.presheaf.obj (op (V y))) := (t.θ (V y) (𝟙 _)).toEquiv.symm.subsingleton
  have : Nontrivial (X.presheaf.obj (op (V y))) :=
    (X.presheaf.germ (V y) x hxy).hom.domain_nontrivial
  exact not_subsingleton (X.presheaf.obj (op (V y))) inferInstance

/-- A globally generated invertible module on a nonempty scheme has a nonzero global section. -/
private theorem exists_ne_zero_of_generatingSections {X : Scheme.{u}} [Nonempty X] (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (σ : M.GeneratingSections) :
    ∃ i, (σ.s i).eval (op ⊤) ≠ 0 := by
  by_contra h
  push Not at h
  have hs : σ.s = fun i ↦ SheafOfModules.sectionsMap (0 : M ⟶ M) (σ.s i) := by
    funext i
    ext V
    change (σ.s i).val V = 0
    rw [← PresheafOfModules.sections_property (σ.s i) (homOfLE (le_top (a := V.unop))).op]
    exact (congrArg (M.val.map _) (h i)).trans (map_zero _)
  have hzero : M.freeHomEquiv.symm σ.s ≫ 𝟙 M = M.freeHomEquiv.symm σ.s ≫ (0 : M ⟶ M) :=
    ((Category.comp_id _).trans (congrArg _ hs)).trans
      (SheafOfModules.freeHomEquiv_symm_comp σ.s (0 : M ⟶ M)).symm
  exact not_isZero_of_isInvertibleModule M
    ((IsZero.iff_id_eq_zero M).2 (σ.epi.left_cancellation _ _ hzero))

private theorem isCoherent_of_ampleIsInvertible {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] : SheafOfModules.IsCoherent M := by
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    ‹DCAG.Ample.IsInvertibleModule X M›
  exact DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X M

/-- An invertible sheaf $\mathcal{L}$ on a nonempty proper scheme over a field has a twist
$\mathcal{L} \otimes \mathcal{B}^{\otimes n}$, $n \ge 0$, by a power of an ample sheaf with $H^1 =
0$ and $H^0 \neq 0$. -/
private theorem exists_hasPrescribedLowCohomology_tensorPowModule (K : Type u) [Field K]
    {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Spec (.of K)) [IsProper f] (L B : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] [DCAG.Ample.IsInvertibleModule X B]
    (hB : DCAG.Ample.IsAmple X B) :
    ∃ n t : ℕ, HasPrescribedLowCohomology K f
      (DCAG.RelativeVeryAmple.tensorModules X L (DCAG.Ample.tensorPowModule X B n)) (t + 1) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hL : SheafOfModules.IsCoherent L := isCoherent_of_ampleIsInvertible L
  obtain ⟨d, hd⟩ :=
    DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f L B hB
  obtain ⟨n₀, hn₀⟩ := DCAG.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple B
    hB L inferInstance hL.isFiniteType
  let n : ℕ := max d n₀.toNat
  obtain ⟨σ, -⟩ := hn₀ (n : ℤ) (by lia)
  let T : X.Modules := DCAG.RelativeVeryAmple.tensorModules X L (DCAG.Ample.tensorPowModule X B n)
  have : DCAG.Ample.IsInvertibleModule X T :=
    DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf _ L _
  have : SheafOfModules.IsCoherent T := isCoherent_of_ampleIsInvertible T
  have hfd := finiteDimensional_cohomologyOverField_of_isProper K f T 0
  let e := DCAG.TensorSheafSpellingIso.monoidalTensorIso X L (DCAG.Ample.tensorPowModule X B n)
  have : DCAG.Ample.IsInvertibleModule X (L ⊗ DCAG.Ample.tensorPowModule X B n) :=
    DCAG.SheafOfModules.isInvertible_of_iso _ _ e.symm
  obtain ⟨i, hi⟩ := exists_ne_zero_of_generatingSections _ σ
  have hinj : Function.Injective (e.hom.app ⊤) := Function.LeftInverse.injective
    (g := e.inv.app ⊤) fun s ↦ congrArg (fun φ ↦ φ.app ⊤ s) e.hom_inv_id
  have : Nontrivial Γ(T, ⊤) := ⟨⟨_, 0, fun h ↦ hi (hinj (h.trans (map_zero _).symm))⟩⟩
  have := (cohomologyOverFieldZeroEquivSections K f T).nontrivial
  exact ⟨n, Module.finrank K (cohomologyOverField K f T 0) - 1,
    (isZero_cohomologyOverField_iff_isZero_hgroup K f T 1).2 (hd n 1 (le_max_left _ _) one_pos),
    hfd, (Nat.sub_add_cancel Module.finrank_pos).symm⟩

/-- Let $p \colon X' \to X$ be the base change of a proper curve over a field $k$ to a field
extension $K$.  Every invertible sheaf $\mathcal{L}$ on $X'$ has a twist $\mathcal{L} \otimes
p^*\mathcal{L}_0$ by an invertible sheaf on $X$ with $H^1 = 0$ and $H^0 \neq 0$. -/
private theorem exists_hasPrescribedLowCohomology_baseChangeTwist_add_one (k K : Type u) [Field k]
    [Field K] [Algebra k K] {X X' : Scheme.{u}} (f : X ⟶ Spec (.of k)) (f' : X' ⟶ Spec (.of K))
    (p : X' ⟶ X) (hp : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [IsProper f] [IsCurve k f] (L : X'.Modules) [DCAG.Ample.IsInvertibleModule X' L] :
    ∃ (L₀ : X.Modules) (t : ℕ), DCAG.Ample.IsInvertibleModule X L₀ ∧
      HasPrescribedLowCohomology K f' (baseChangeTwist p L L₀) (t + 1) := by
  have : AlgebraicGeometry.IsNoetherian X :=
    AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType f
  have : X.IsSeparated :=
    AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated f
  obtain ⟨A, hAinv, hA⟩ := Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one X
    (IsCurve.topologicalKrullDim_eq_one (k := k) f)
  have : DCAG.Ample.IsInvertibleModule X A := hAinv
  have : IsAffineHom p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : IsProper f' := MorphismProperty.of_isPullback hp ‹IsProper f›
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
  have : Surjective p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : Nonempty X' := p.surjective.nonempty
  obtain ⟨n, t, h⟩ := exists_hasPrescribedLowCohomology_tensorPowModule K f' L
    ((Scheme.Modules.pullback p).obj A)
    (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple X' _
      (Scheme.Modules.isAmple_pullback_of_isAffineHom p A hA))
  exact ⟨DCAG.Ample.tensorPowModule X A n, t, inferInstance, h.of_iso
    (DCAG.RelativeVeryAmple.tensorModulesMapIso X' (Iso.refl L)
      (DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso p A n)).symm⟩

/-! ### Rational points of a smooth scheme over a separably closed field -/

/-- Rational closed points are dense on a smooth scheme $X$ over a separably closed field $k$: every
nonempty open subset contains a closed point $x$ with $k \cong \kappa(x)$. -/
@[sga "3 VIA 2.5.4" "special case", sga "6 X 7.18.2" "(a), special case"]
theorem exists_isClosed_bijective_residueField_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] {U : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, IsClosed ({x} : Set X) ∧
      Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom := by
  obtain ⟨x, hx, hxU⟩ :=
    (dense_closedPoints_with_finite_separable_residueField_of_smooth f).exists_mem_open hU hne
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have := hx.2.1
  have := hx.2.2
  exact ⟨x, hxU, mem_closedPoints_iff.mp hx.1, IsSepClosed.algebraMap_bijective k _⟩

/-- Let $x$ be a point of a scheme over $k$ with $k \cong \kappa(x)$.  Then
$\operatorname{Spec} \kappa(x) \to \operatorname{Spec} k$ is an isomorphism. -/
private theorem isIso_fromSpecResidueField_comp (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {x : X}
    (hbij : Function.Bijective
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom) :
    IsIso (X.fromSpecResidueField x ≫ f) := by
  have key : Spec.preimage (X.fromSpecResidueField x ≫ f) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (X.fromSpecResidueField x ≫ f).appTop ≫
        (Scheme.ΓSpecIso _).hom := by
    conv_rhs => rw [← Spec.map_preimage (X.fromSpecResidueField x ≫ f)]
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [Scheme.Hom.comp_appTop, Category.assoc, fromSpecResidueField_appTop] at key
  have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  rw [← Spec.map_preimage (X.fromSpecResidueField x ≫ f), key]
  infer_instance

/-- Let $x$ be a closed point of a scheme over $k$ with $k \cong \kappa(x)$.  The reduced closed
subscheme $\{x\}$ maps isomorphically to $\operatorname{Spec} k$. -/
private theorem isIso_vanishingIdeal_subschemeι_comp (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {x : X} (hx : IsClosed ({x} : Set X))
    (hbij : Function.Bijective
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom) :
    IsIso ((Scheme.IdealSheafData.vanishingIdeal
      (⟨{x}, hx⟩ : TopologicalSpace.Closeds X)).subschemeι ≫ f) := by
  set I := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : TopologicalSpace.Closeds X) with hI
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.1 hx
  have hker : I.subschemeι.ker = (X.fromSpecResidueField x).ker := by
    rw [I.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range, hI]
    congr 1
    apply TopologicalSpace.Closeds.ext
    rw [TopologicalSpace.Closeds.coe_closure, Scheme.range_fromSpecResidueField]
    exact hx.closure_eq.symm
  let ψ : Spec (X.residueField x) ⟶ I.subscheme :=
    IsClosedImmersion.lift I.subschemeι (X.fromSpecResidueField x) hker.le
  have hψ : ψ ≫ I.subschemeι = X.fromSpecResidueField x := IsClosedImmersion.lift_fac _ _ _
  have : IsIso ψ :=
    IsClosedImmersion.isIso_of_ker_eq (X.fromSpecResidueField x) I.subschemeι ψ hψ hker.symm
  have : IsIso (ψ ≫ I.subschemeι ≫ f) := by
    rw [← Category.assoc, hψ]
    exact isIso_fromSpecResidueField_comp k f hbij
  exact IsIso.of_isIso_comp_left ψ _

/-! ### One step of the descending induction -/

/-- Let $g \colon Z \to \operatorname{Spec} K$ be an isomorphism and $\mathcal{N}$ an invertible
module on $Z$.  Then $\dim_K H^0(Z, \mathcal{N}) = 1$. -/
private theorem finrank_cohomologyOverField_zero_eq_one_of_isIso (K : Type u) [Field K]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of K)) [IsIso g] (N : Z.Modules)
    [DCAG.SheafOfModules.IsInvertible Z.presheaf
      (structureSheafRing Z.toRingedSpace).property N] :
    Module.finrank K (cohomologyOverField K g N 0) = 1 := by
  have : Subsingleton Z := g.homeomorph.injective.subsingleton
  obtain ⟨e⟩ : Nonempty (N ≅ SheafOfModules.unit Z.ringCatSheaf) :=
    DCAG.SheafOfModules.nonempty_iso_unit_of_discreteTopology Z N
  rw [finrank_cohomologyOverField_eq_of_iso K g e 0,
    finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections]
  let : Algebra K Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom.toAlgebra
  have : IsIso g.appTop := inferInstanceAs (IsIso (g.app ⊤))
  have h : Function.Bijective (Algebra.linearMap K Γ(Z, ⊤)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop)
  rw [← (LinearEquiv.ofBijective _ h).finrank_eq, Module.finrank_self]

/-- Let $i \colon Z \to X$ be a morphism and $s$ a global section of $\mathcal{M}$ that does not
vanish at $i(z)$.  Then the image of $s$ in $H^0(X, i_*i^*\mathcal{M})$ is not zero. -/
private theorem cohomologyOverFieldMap_unit_ne_zero (K : Type u) [Field K] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (i : Z ⟶ X) (M : X.Modules) (s : Γ(M, ⊤)) (z : Z)
    (hz : i.base z ∈ DCAG.Ample.nonvanishingLocus M s) :
    cohomologyOverFieldMap K f
      ((modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app M) 0
      ((cohomologyOverFieldZeroEquivSections K f M).symm s) ≠ 0 := by
  intro h
  let β : M ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
    (modulePullbackPushforwardAdjunction i.toLRSHom.toShHom).unit.app M
  let e := cohomologyOverFieldZeroEquivSections K f M
  exact app_top_unit_ne_zero_of_mem_nonvanishingLocus i M s z hz <|
    calc Scheme.Modules.Hom.app β ⊤ s
      _ = Scheme.Modules.Hom.app β ⊤ (e (e.symm s)) :=
          congrArg (fun t ↦ Scheme.Modules.Hom.app β ⊤ t) (e.apply_symm_apply s).symm
      _ = cohomologyOverFieldZeroEquivSections K f _ (cohomologyOverFieldMap K f β 0 (e.symm s)) :=
          (cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap K f β (e.symm s)).symm
      _ = 0 := (congrArg (cohomologyOverFieldZeroEquivSections K f _) h).trans
          (cohomologyOverFieldZeroEquivSections_zero K f _)

/-- Let $\mathcal{M}$ be an invertible sheaf on $X$ with $H^1 = 0$ and $\dim_K H^0 = t + 1$, and
let $Z \subseteq X$ be a closed subscheme with $Z \cong \operatorname{Spec} K$ at which a global
section of $\mathcal{M}$ does not vanish.  Then $\mathcal{I}_Z \otimes \mathcal{M}$ has $H^1 = 0$
and $\dim_K H^0 = t$. -/
private theorem hasPrescribedLowCohomology_idealSheaf_tensor (K : Type u) [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (C : X.IdealSheafData) [IsIso (C.subschemeι ≫ f)]
    (M : X.Modules) (hM : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M)
      {t : ℕ}
    (h : HasPrescribedLowCohomology K f M (t + 1)) (s : Γ(M, ⊤)) (z : C.subscheme)
    (hz : C.subschemeι.base z ∈ DCAG.Ample.nonvanishingLocus M s) :
    HasPrescribedLowCohomology K f (DCAG.RelativeVeryAmple.tensorModules X
      (DCAG.Divisors.idealSheafOfModules C) M) t := by
  have : DCAG.SheafOfModules.IsInvertible C.subscheme.presheaf
      (structureSheafRing C.subscheme.toRingedSpace).property
      ((Scheme.Modules.pullback C.subschemeι).obj M) :=
    @DCAG.InvertiblePullback.isInvertible_pullback _ _ C.subschemeι.toLRSHom.toShHom M hM
  have hone : Module.finrank K (cohomologyOverField K f ((Scheme.Modules.pushforward
      C.subschemeι).obj ((Scheme.Modules.pullback C.subschemeι).obj M)) 0) = 1 :=
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion K C.subschemeι f
      ((Scheme.Modules.pullback C.subschemeι).obj M) 0).toLinearEquiv.finrank_eq.symm.trans
        (finrank_cohomologyOverField_zero_eq_one_of_isIso K _ _)
  obtain ⟨_, hS⟩ := DCAG.Divisors.exists_shortExact_invertibleTwist C M hM
  exact hasPrescribedLowCohomology_of_shortExact K f hS t h hone
    (cohomologyOverFieldMap_unit_ne_zero K f C.subschemeι M s z hz)

/-- The twist of $\mathcal{L}$ by $\mathcal{I} \otimes \mathcal{L}_0$, for an ideal sheaf
$\mathcal{I}$ whose inverse image $\mathcal{J}$ is an effective Cartier divisor, is $\mathcal{J}
\otimes (\mathcal{L} \otimes p^*\mathcal{L}_0)$. -/
private def baseChangeTwistIdealIso {X X' : Scheme.{u}} (p : X' ⟶ X) (L : X'.Modules)
    (L₀ : X.Modules) (I : X.IdealSheafData) [DCAG.Divisors.IsEffectiveCartierDivisor I]
    (hI : DCAG.Divisors.IsEffectiveCartierDivisor (I.comap p)) :
    baseChangeTwist p L (DCAG.RelativeVeryAmple.tensorModules X
        (DCAG.Divisors.idealSheafOfModules I) L₀) ≅
      DCAG.RelativeVeryAmple.tensorModules X' (DCAG.Divisors.idealSheafOfModules (I.comap p))
        (baseChangeTwist p L L₀) :=
  DCAG.RelativeVeryAmple.tensorModulesMapIso X' (Iso.refl L)
      (DCAG.RelativeVeryAmple.pullbackTensorModulesIso p _ L₀ ≪≫
        DCAG.RelativeVeryAmple.tensorModulesMapIso X'
          (DCAG.Divisors.pullbackIdealSheafComapIso p I hI) (Iso.refl _)) ≪≫
    (DCAG.TensorSheafSpellingIso.tensorModulesAssociator X' L _ _).symm ≪≫
    DCAG.RelativeVeryAmple.tensorModulesMapIso X'
      (DCAG.Algebraization.tensorModulesBraidingIso X' L _) (Iso.refl _) ≪≫
    DCAG.TensorSheafSpellingIso.tensorModulesAssociator X' _ L _

section Step

variable (k K : Type u) [Field k] [Field K] [Algebra k K] {X X' : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (f' : X' ⟶ Spec (.of K)) (p : X' ⟶ X)
  (hp : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include hp

/-- Let $k$ be separably closed, $X$ smooth over $k$ and $X' = X_K$.  A nonzero global section of an
invertible sheaf on $X'$ does not vanish at some point over a rational closed point of $X$. -/
private theorem exists_mem_nonvanishingLocus_of_isSepClosed [IsSepClosed k] [Smooth f]
    (M : X'.Modules) [hM : DCAG.Ample.IsInvertibleModule X' M] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    ∃ y ∈ DCAG.Ample.nonvanishingLocus M s, IsClosed ({p.base y} : Set X) ∧
      Function.Bijective
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (p.base y)).hom := by
  have : DCAG.SheafOfModules.IsInvertible X'.sheaf.obj X'.ringCatSheaf.property M := hM
  have : Smooth f' := MorphismProperty.of_isPullback hp ‹Smooth f›
  have : IsReduced X' := isReduced_of_smooth f'
  have : UniversallyOpen p := MorphismProperty.of_isPullback hp.flip (universallyOpen_of_field k _)
  have ho : IsOpen (DCAG.Ample.nonvanishingLocus M s) := by
    rw [← nonvanishingLocus_sectionsOfTop_eq]
    exact DCAG.SheafOfModules.isOpen_nonvanishingLocus (X := X'.toRingedSpace) M _
  have hne : (DCAG.Ample.nonvanishingLocus M s).Nonempty := by
    rw [← nonvanishingLocus_sectionsOfTop_eq]
    exact nonempty_nonvanishingLocus_of_ne_zero M s hs
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := exists_isClosed_bijective_residueField_of_isSepClosed k f
    (p.isOpenMap _ ho) (hne.image _)
  exact ⟨y, hy, hx⟩

/-- Let $x$ be a closed point of $X$ with $k \cong \kappa(x)$ and $Z$ its inverse image in $X' =
X_K$. Then $Z$ maps isomorphically to $\operatorname{Spec} K$. -/
private theorem isIso_comap_vanishingIdeal_subschemeι_comp {x : X} (hx : IsClosed ({x} : Set X))
    (hbij : Function.Bijective
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom) :
    IsIso (((Scheme.IdealSheafData.vanishingIdeal
      (⟨{x}, hx⟩ : TopologicalSpace.Closeds X)).comap p).subschemeι ≫ f') := by
  set I := Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : TopologicalSpace.Closeds X)
  have := isIso_vanishingIdeal_subschemeι_comp k f hx hbij
  have : IsIso (pullback.fst p I.subschemeι ≫ f') :=
    ((IsPullback.of_hasPullback p I.subschemeι).flip.paste_vert hp).isIso_snd_of_isIso
  rw [← Scheme.IdealSheafData.comapIso_hom_fst, Category.assoc]
  infer_instance

/-- Let $k$ be separably closed, $X$ a smooth curve over $k$ and $X' = X_K$, and let $s \neq 0$ be
a global section of an invertible sheaf on $X'$.  There is an effective Cartier divisor on $X$
whose inverse image in $X'$ is an effective Cartier divisor $Z \cong \operatorname{Spec} K$ at
which $s$ does not vanish. -/
private theorem exists_effectiveCartierDivisor_of_isSepClosed [IsSepClosed k] [IsCurve k f]
    [Smooth f] (M : X'.Modules) [DCAG.Ample.IsInvertibleModule X' M] (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    ∃ I : X.IdealSheafData, DCAG.Divisors.IsEffectiveCartierDivisor I ∧
      DCAG.Divisors.IsEffectiveCartierDivisor (I.comap p) ∧
      IsIso ((I.comap p).subschemeι ≫ f') ∧ ∃ z : (I.comap p).subscheme,
        (I.comap p).subschemeι.base z ∈ DCAG.Ample.nonvanishingLocus M s := by
  obtain ⟨y, hy, hx, hbij⟩ := exists_mem_nonvanishingLocus_of_isSepClosed k K f f' p hp M s hs
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨{p.base y}, hx⟩ : TopologicalSpace.Closeds X)
  have hI : DCAG.Divisors.IsEffectiveCartierDivisor I :=
    ((isEffectiveCartierDivisor_closedPoint_tfae_of_isCurve k f hx).out 1 4).1
      (((isRegular_iff_regular_stalks X).1 (isRegular_of_smooth_over_field f)).2 _)
  have : Flat p := MorphismProperty.of_isPullback hp.flip inferInstance
  obtain ⟨z, hz⟩ : y ∈ Set.range (I.comap p).subschemeι.base := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact Set.mem_singleton _
  exact ⟨I, hI, DCAG.Divisors.isPullbackDefined_of_flat p I hI,
    isIso_comap_vanishingIdeal_subschemeι_comp k K f f' p hp hx hbij, z, hz ▸ hy⟩

/-- Let $k$ be separably closed, $X$ a smooth curve over $k$ and $X' = X_K$.  If the twist
$\mathcal{L} \otimes p^*\mathcal{L}_0$ has $H^1 = 0$ and $\dim_K H^0 = t + 2$, then the twist by
$\mathcal{I} \otimes \mathcal{L}_0$, for the ideal sheaf $\mathcal{I}$ of a suitable rational
point of $X$, has $H^1 = 0$ and $\dim_K H^0 = t + 1$. -/
private theorem exists_hasPrescribedLowCohomology_baseChangeTwist_of_add_one [IsSepClosed k]
    [IsCurve k f] [Smooth f] (L : X'.Modules) [DCAG.Ample.IsInvertibleModule X' L]
    (L₀ : X.Modules) [DCAG.Ample.IsInvertibleModule X L₀] (t : ℕ)
    (h : HasPrescribedLowCohomology K f' (baseChangeTwist p L L₀) (t + 2)) :
    ∃ L₁ : X.Modules, DCAG.Ample.IsInvertibleModule X L₁ ∧
      HasPrescribedLowCohomology K f' (baseChangeTwist p L L₁) (t + 1) := by
  have hM : DCAG.Ample.IsInvertibleModule X' (baseChangeTwist p L L₀) :=
    DCAG.SheafOfModules.tensorProduct_isInvertible X'.presheaf _ L _
  have := h.finiteDimensional_zero
  have : Nontrivial (cohomologyOverField K f' (baseChangeTwist p L L₀) 0) :=
    Module.finrank_pos_iff.1 (by rw [h.finrank_zero]; lia)
  have := (cohomologyOverFieldZeroEquivSections K f' (baseChangeTwist p L L₀)).symm.nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(baseChangeTwist p L L₀, ⊤))
  obtain ⟨I, hI, hC, _, z, hz⟩ :=
    exists_effectiveCartierDivisor_of_isSepClosed k K f f' p hp (baseChangeTwist p L L₀) s hs
  have : DCAG.Ample.IsInvertibleModule X (DCAG.Divisors.idealSheafOfModules I) := hI
  exact ⟨DCAG.RelativeVeryAmple.tensorModules X (DCAG.Divisors.idealSheafOfModules I) L₀,
    DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf _ _ _,
    (hasPrescribedLowCohomology_idealSheaf_tensor K f' (I.comap p) (baseChangeTwist p L L₀) hM
      h s z hz).of_iso (baseChangeTwistIdealIso p L L₀ I hC).symm⟩

/-! ### The twist -/

/-- Let $k$ be a separably closed field, $X$ a smooth proper curve over $k$ and $p \colon X' \to
X$ its base change to a field extension $K$.  Every invertible sheaf $\mathcal{L}$ on $X'$ has a
twist $\mathcal{L} \otimes p^*\mathcal{L}_0$ by an invertible sheaf on $X$ with $\dim_K H^0 = 1$
and $H^1 = 0$. -/
theorem exists_hasPrescribedLowCohomology_baseChangeTwist [IsSepClosed k] [IsProper f]
    [IsCurve k f] [Smooth f] (L : X'.Modules) [DCAG.Ample.IsInvertibleModule X' L] :
    ∃ L₀ : X.Modules, DCAG.Ample.IsInvertibleModule X L₀ ∧
      HasPrescribedLowCohomology K f' (baseChangeTwist p L L₀) 1 := by
  obtain ⟨L₀, t, hL₀, h⟩ :=
    exists_hasPrescribedLowCohomology_baseChangeTwist_add_one k K f f' p hp L
  induction t generalizing L₀ with
  | zero => exact ⟨L₀, hL₀, h⟩
  | succ t ih =>
      obtain ⟨L₁, hL₁, h₁⟩ :=
        exists_hasPrescribedLowCohomology_baseChangeTwist_of_add_one k K f f' p hp L L₀ t h
      exact ih L₁ hL₁ h₁

end Step

/-- Let $k$ be a separably closed field, $X$ a smooth projective curve over $k$, $K/k$ a field
extension and $p \colon X' \to X$ the base change.  For every invertible sheaf $\mathcal{L}$ on
$X'$ there is an invertible sheaf $\mathcal{L}_0$ on $X$ with $\dim_K H^0(X', \mathcal{L} \otimes
p^*\mathcal{L}_0) = 1$ and $\dim_K H^1(X', \mathcal{L} \otimes p^*\mathcal{L}_0) = 0$. -/
@[stacks 0B9Y "for X_K given as any pullback square of X ⟶ Spec k along Spec K ⟶ Spec k, with \
L ⊗ L₀|_{X_K} the twist baseChangeTwist p L L₀ = L ⊗ p^*L₀"]
theorem exists_invertible_baseChangeTwist_finrank_eq_one_of_isSepClosed
    (k K : Type u) [Field k] [IsSepClosed k] [Field K] [Algebra k K]
    {X X' : Scheme.{u}} (f : X ⟶ Spec (.of k)) (f' : X' ⟶ Spec (.of K)) (p : X' ⟶ X)
    (hp : IsPullback p f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [IsCurve k f] [Smooth f] (hproj : IsProjective f)
    (L : X'.Modules) [DCAG.Ample.IsInvertibleModule X' L] :
    ∃ L₀ : X.Modules, DCAG.Ample.IsInvertibleModule X L₀ ∧
      Module.finrank K (cohomologyOverField K f' (baseChangeTwist p L L₀) 0) = 1 ∧
      Module.finrank K (cohomologyOverField K f' (baseChangeTwist p L L₀) 1) = 0 := by
  have : IsProper f := hproj.isProper
  obtain ⟨L₀, hL₀, h⟩ := exists_hasPrescribedLowCohomology_baseChangeTwist k K f f' p hp L
  exact ⟨L₀, hL₀, h.finrank_zero, h.finrank_one⟩

end AlgebraicGeometry

end
