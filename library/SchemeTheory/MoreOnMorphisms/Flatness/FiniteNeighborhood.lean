/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.FibreComparison
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldSpecMap

/-!
# An étale neighbourhood over which a quasi-finite morphism is finite

A morphism locally of finite type becomes finite on an open neighbourhood of a point isolated in its
fibre, after an elementary étale base change. This open has one point over the distinguished point,
with the same residue field. The property is stable under further elementary étale base changes.

## Main definitions

* `DCAG.Flatness.IsFiniteNeighborhoodAt`: the property of such an open.

## Main results

* `DCAG.Flatness.exists_etaleNeighborhood_finiteAt`: the existence (Tag 02LK).
* `DCAG.Flatness.isFiniteNeighborhoodAt_baseChange`: stability under elementary étale
  neighbourhoods.
* `DCAG.Flatness.pullback_fst_residueFieldMap_isIso_of_elementary`: residue fields do not change
  over the distinguished point of an elementary étale neighbourhood.

## References

* [Stacks Project, Lemma 37.41.1 (Tag 02LK)](https://stacks.math.columbia.edu/tag/02LK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace DCAG.Flatness

/-- The inclusion of the fibre over `y = f x` sends the point given by `x` to `x`. -/
lemma fiberι_cast_asFiber {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    {y : Y} (h : f x = y) : f.fiberι y (h ▸ f.asFiber x) = x := by
  cases h
  exact f.fiberι_asFiber x

/-- A point of a fibre is isolated in it if and only if its image in the source is isolated in its
fibre. -/
lemma isIsolatedPoint_asFiber_fiberι_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {y : Y} (a : f.fiber y) :
    IsIsolatedPoint (f.asFiber (f.fiberι y a)) ↔ IsIsolatedPoint a := by
  have key (x : X) (hx : f.fiberι y a = x) :
      IsIsolatedPoint (f.asFiber x) ↔ IsIsolatedPoint a := by
    obtain rfl : f x = y := by rw [← hx, f.apply_fiberι]
    rw [(f.fiberι (f x)).isEmbedding.injective (hx.trans (f.fiberι_asFiber x).symm)]
  exact key _ rfl

/-- In a pullback square, the residue field map of the projection `i` at `z` is an isomorphism when
that of the opposite map `b` is one at `j z`. -/
private lemma isIso_residueFieldMap_of_isPullback {X Y Z U : Scheme.{u}} {i : Z ⟶ X}
    {j : Z ⟶ U} {m : X ⟶ Y} {b : U ⟶ Y} (hpb : IsPullback i j m b) (z : Z)
    (h : IsIso (b.residueFieldMap (j z))) : IsIso (i.residueFieldMap z) := by
  have hj : pullback.fst b m (hpb.flip.isoPullback.hom z) = j z := by
    rw [← Scheme.Hom.comp_apply, hpb.flip.isoPullback_hom_fst]
  have := isIso_residueFieldMap_comp hpb.flip.isoPullback.hom (pullback.snd b m) z inferInstance
    (pullback_snd_residueFieldMap_isIso b m _ (hj ▸ h))
  rwa [hpb.flip.isoPullback_hom_snd] at this

/-- The projection to `X` of a base change along an elementary étale neighbourhood induces an
isomorphism on residue fields at every point lying over the distinguished point. -/
lemma pullback_fst_residueFieldMap_isIso_of_elementary
    {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (U : EtaleNeighborhood S s) (hU : U.IsElementary)
    (y : (pullback f U.toBase : Scheme).carrier)
    (hy : pullback.snd f U.toBase y = U.point) :
    IsIso ((pullback.fst f U.toBase).residueFieldMap y) :=
  isIso_residueFieldMap_of_isPullback (IsPullback.of_hasPullback f U.toBase) y
    (hy ▸ U.isElementary_iff.1 hU)

/-- Let `i : Z ⟶ X`, `j : Z ⟶ U` be the base change of `m : X ⟶ Y` and `b : U ⟶ Y`, and let `u` be a
point of `U` with the same residue field as `b u`. If there is exactly one point of `X` over `b u`,
there is exactly one point of `Z` over `u`. -/
private lemma existsUnique_point_of_isPullback {X Y Z U : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ U}
    {m : X ⟶ Y} {b : U ⟶ Y} (h : IsPullback i j m b) (u : U) [IsIso (b.residueFieldMap u)]
    (huniq : ∃! x, m x = b u) : ∃! z, j z = u := by
  obtain ⟨x, hx, hux⟩ := huniq
  let φ := restrictedFiberMap m j i b h.w u
  have : IsIso φ := (isPullback_fiberToSpecResidueField_of_isPullback h u).isIso_fst_of_isIso
    inferInstance
  have hφ (a) : m.fiberι (b u) (φ a) = x := hux _ (m.apply_fiberι _ _)
  refine existsUnique_of_exists_of_unique ?_ fun z z' hz hz' ↦ ?_
  · obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback h x u hx
    exact ⟨z, hz⟩
  · obtain ⟨a, rfl⟩ : z ∈ Set.range (j.fiberι u) := by rwa [j.range_fiberι]
    obtain ⟨a', rfl⟩ : z' ∈ Set.range (j.fiberι u) := by rwa [j.range_fiberι]
    rw [φ.homeomorph.injective ((m.fiberι _).isEmbedding.injective ((hφ a).trans (hφ a').symm))]

/-- Let `P` be a prime of an `A`-algebra `B` lying over `p`. If `κ(p) → κ(P)` is bijective, then
`Spec B ⟶ Spec A` induces an isomorphism of residue fields at `P`. -/
private lemma isIso_residueFieldMap_specMap {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [hP : P.IsPrime] [P.LiesOver p]
    (hbij : Function.Bijective
      (Ideal.ResidueField.mapₐ p P (Algebra.ofId A B) (P.over_def p))) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap A B))).residueFieldMap
      (⟨P, hP⟩ : PrimeSpectrum B)) := by
  obtain rfl : p = P.comap (algebraMap A B) := P.over_def p
  have h : IsIso (CommRingCat.ofHom (Ideal.ResidueField.map
      (PrimeSpectrum.comap (algebraMap A B) ⟨P, hP⟩).asIdeal P (algebraMap A B) rfl)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact residueFieldMap_specMap (CommRingCat.ofHom (algebraMap A B)) ⟨P, hP⟩ ▸
    IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' h (Iso.isIso_inv _))

/-- An open in an étale base change that is finite over the new base and has exactly one point over
the distinguished point, mapping to `x` with the same residue field. -/
def IsFiniteNeighborhoodAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (U : EtaleNeighborhood S (f x))
    (V : (pullback f U.toBase).Opens) : Prop :=
  IsFinite (V.ι ≫ pullback.snd f U.toBase) ∧
    (∃! v : V, (V.ι ≫ pullback.snd f U.toBase) v = U.point) ∧
    ∀ v : V, (V.ι ≫ pullback.snd f U.toBase) v = U.point →
      (V.ι ≫ pullback.fst f U.toBase) v = x ∧
        IsIso ((V.ι ≫ pullback.fst f U.toBase).residueFieldMap v)

/-- A finite open after an elementary étale change of the base, with its distinguished-fibre and
residue-field specifications. -/
structure FiniteNeighborhoodAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) where
  /-- The elementary étale neighbourhood of the image point to which we pass. -/
  neighborhood : EtaleNeighborhood S (f x)
  /-- The neighbourhood is elementary. -/
  elementary : neighborhood.IsElementary
  /-- The open subscheme of the base change which is finite over the new base. -/
  openSubscheme : (pullback f neighborhood.toBase).Opens
  /-- The finiteness, uniqueness and residue-field properties of the open subscheme. -/
  spec : IsFiniteNeighborhoodAt f x neighborhood openSubscheme

/-- Let `f` map the affine open `V` of `X` to the affine open `U` of `S`, with rings of sections `B`
and `A`, and let `R` be an `A`-algebra. The spectrum of `R ⊗_A B` is an open subscheme of the base
change of `f` to `Spec R`. -/
private lemma exists_isOpenImmersion_spec_tensorProduct {X S : Scheme.{u}} (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hUV : V ≤ f ⁻¹ᵁ U)
    [Algebra Γ(S, U) Γ(X, V)] (halg : algebraMap Γ(S, U) Γ(X, V) = (f.appLE U V hUV).hom)
    (R : Type u) [CommRing R] [Algebra Γ(S, U) R] :
    letI b := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R)) ≫ hU.fromSpec
    ∃ g : Spec (.of (R ⊗[Γ(S, U)] Γ(X, V))) ⟶ pullback f b, IsOpenImmersion g ∧
      g ≫ pullback.fst f b = Spec.map (CommRingCat.ofHom
        Algebra.TensorProduct.includeRight.toRingHom) ≫ hV.fromSpec ∧
      g ≫ pullback.snd f b =
        Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[Γ(S, U)] Γ(X, V)))) := by
  let φ := CommRingCat.ofHom (algebraMap Γ(S, U) R)
  let ψ := CommRingCat.ofHom (algebraMap Γ(S, U) Γ(X, V))
  have hψ : ψ = f.appLE U V hUV := CommRingCat.hom_ext halg
  let e : Spec (.of (R ⊗[Γ(S, U)] Γ(X, V))) ≅ pullback (Spec.map ψ) (Spec.map φ) :=
    (pullbackSpecIso _ _ _).symm ≪≫ pullbackSymmetry _ _
  have h₁ : e.hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullbackSpecIso_inv_snd ..
  have h₂ : e.hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[Γ(S, U)] Γ(X, V)))) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact pullbackSpecIso_inv_fst ..
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  refine ⟨e.hom ≫ pullback.map _ _ _ _ hV.fromSpec (𝟙 _) hU.fromSpec
    (hψ ▸ IsAffineOpen.SpecMap_appLE_fromSpec ..) (by simp [φ]), inferInstance, ?_, ?_⟩
  · rw [Category.assoc, pullback.map, pullback.lift_fst, reassoc_of% h₁]
  · rw [Category.assoc, pullback.map, pullback.lift_snd, Category.comp_id, h₂]

/-- Let `g : Spec A ⟶ Z` be an open immersion over `Spec R`. If the localization `A_e` is a finite
`R`-module, then the image in `Z` of the basic open of `e` is finite over `Spec R`. -/
private lemma isFinite_image_basicOpen {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {Z : Scheme.{u}} (g : Spec (.of A) ⟶ Z) [IsOpenImmersion g] (p : Z ⟶ Spec (.of R))
    (hp : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A))) (e : A)
    [Module.Finite R (Localization.Away e)] :
    IsFinite ((g ''ᵁ PrimeSpectrum.basicOpen e).ι ≫ p) := by
  let a : Spec (.of (Localization.Away e)) ⟶ Z :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away e))) ≫ g
  have ha : a.opensRange = g ''ᵁ PrimeSpectrum.basicOpen e := by
    rw [Scheme.Hom.opensRange_comp]
    congr 1
    exact TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)
  have : MorphismProperty.RespectsIso @IsFinite :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [← ha, ← MorphismProperty.cancel_left_of_respectsIso @IsFinite a.isoOpensRange.hom,
    Scheme.Hom.isoOpensRange_hom_ι_assoc, Category.assoc, hp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

/-- An étale algebra `R` over the sections on an affine open `U` of `S`, with a prime `P` over the
prime of a point `s` of `U`, as an étale neighbourhood of `s`. -/
private noncomputable def EtaleNeighborhood.ofAlgebra {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {s : S} (hs : s ∈ U) (R : Type u) [CommRing R] [Algebra Γ(S, U) R]
    [Algebra.Etale Γ(S, U) R] (P : PrimeSpectrum R)
    [P.asIdeal.LiesOver (hU.primeIdealOf ⟨s, hs⟩).asIdeal] : EtaleNeighborhood S s where
  scheme := Spec (.of R)
  point := P
  toBase := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R)) ≫ hU.fromSpec
  etale_toBase :=
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R))) :=
      HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
    have := hU.isOpenImmersion_fromSpec
    inferInstance
  map_point := (Scheme.Hom.comp_apply _ _ _).trans <| (congrArg hU.fromSpec
    (PrimeSpectrum.ext (P.asIdeal.over_def _).symm)).trans (hU.fromSpec_primeIdealOf ⟨s, hs⟩)

/-- The étale neighbourhood of `s` given by `R` and `P` is elementary if `κ(s) → κ(P)` is
bijective. -/
private lemma EtaleNeighborhood.isElementary_ofAlgebra {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {s : S} (hs : s ∈ U) (R : Type u) [CommRing R] [Algebra Γ(S, U) R]
    [Algebra.Etale Γ(S, U) R] (P : PrimeSpectrum R)
    [P.asIdeal.LiesOver (hU.primeIdealOf ⟨s, hs⟩).asIdeal]
    (hbij : Function.Bijective (Ideal.ResidueField.mapₐ (hU.primeIdealOf ⟨s, hs⟩).asIdeal P.asIdeal
      (Algebra.ofId Γ(S, U) R) (P.asIdeal.over_def _))) :
    (EtaleNeighborhood.ofAlgebra hU hs R P).IsElementary :=
  have := hU.isOpenImmersion_fromSpec
  (EtaleNeighborhood.isElementary_iff _).2 <|
    isIso_residueFieldMap_comp (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R))) hU.fromSpec P
      (isIso_residueFieldMap_specMap _ P.asIdeal hbij) inferInstance

/-- The statement of `exists_etaleNeighborhood_finiteAt`, for given affine opens `U ⊆ S` and
`V ⊆ f⁻¹ U` with `x ∈ V`. -/
private lemma nonempty_finiteNeighborhoodAt_of_isAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] {x : X} (hx : IsIsolatedPoint (f.asFiber x)) {U : S.Opens}
    (hU : IsAffineOpen U) (hxU : f x ∈ U) {V : X.Opens} (hV : IsAffineOpen V) (hxV : x ∈ V)
    (hUV : V ≤ f ⁻¹ᵁ U) : Nonempty (FiniteNeighborhoodAt f x) := by
  have hft := f.finiteType_appLE hU hV hUV
  algebraize [(f.appLE U V hUV).hom]
  have : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.LiesOver (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal :=
    ⟨congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hUV hxV).symm⟩
  have : Algebra.QuasiFiniteAt Γ(S, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    (f.quasiFiniteAt_iff_isOpen_singleton_asFiber.2 hx).quasiFiniteAt hV hU hUV hxV
  obtain ⟨R, _, _, _, P, hP, hPp, e, -, P', hP', hP'P, hP'q, heP', hbij, _, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let t : PrimeSpectrum R := ⟨P, hP⟩
  have : t.asIdeal.LiesOver (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal := hPp
  let N := EtaleNeighborhood.ofAlgebra hU hxU R t
  have hN : N.IsElementary := EtaleNeighborhood.isElementary_ofAlgebra hU hxU R t hbij
  obtain ⟨g, _, hg₁, hg₂⟩ := exists_isOpenImmersion_spec_tensorProduct f hU hV hUV rfl R
  let W := g ''ᵁ PrimeSpectrum.basicOpen e
  let v : W.toScheme := ⟨g ⟨P', hP'⟩, _, heP', rfl⟩
  have hsnd (q) := congr($hg₂ q)
  have hv : pullback.snd f N.toBase v.1 = t :=
    (hsnd _).trans (PrimeSpectrum.ext (P'.over_def P).symm)
  have hvx : pullback.fst f N.toBase v.1 = x :=
    congr($hg₁ (⟨P', hP'⟩ : Spec _)).trans <|
      (congrArg hV.fromSpec (PrimeSpectrum.ext hP'q)).trans (hV.fromSpec_primeIdealOf ⟨x, hxV⟩)
  have hunique (z : W) (hz : pullback.snd f N.toBase z.1 = t) : z = v := by
    obtain ⟨_, q, hq, rfl⟩ := z
    have hqP : q.asIdeal.LiesOver P := ⟨congrArg PrimeSpectrum.asIdeal (hz.symm.trans (hsnd q))⟩
    exact Subtype.ext (congrArg g (PrimeSpectrum.ext (huniq _ q.isPrime hqP hq)))
  refine ⟨⟨N, hN, W, isFinite_image_basicOpen g _ hg₂ e, ⟨v, hv, hunique⟩, fun z hz ↦ ?_⟩⟩
  obtain rfl := hunique z hz
  exact ⟨hvx, isIso_residueFieldMap_comp W.ι (pullback.fst f N.toBase) v inferInstance
    (pullback_fst_residueFieldMap_isIso_of_elementary f (f x) N hN v.1 hv)⟩

/-- **Tag 02LK**: a morphism locally of finite type becomes finite near a point isolated in its
fibre after an elementary étale base change. -/
@[stacks 02LK, ega "IV 18.12.1"]
theorem exists_etaleNeighborhood_finiteAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (hx : IsIsolatedPoint (f.asFiber x)) :
    Nonempty (FiniteNeighborhoodAt f x) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (x := f x) trivial
  obtain ⟨V, hV, hxV, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) (x := x) hxU
  exact nonempty_finiteNeighborhoodAt_of_isAffineOpen f hx hU hxU hV hxV hUV

/-- A choice of finite neighbourhood of a point isolated in its fibre. -/
noncomputable def finiteNeighborhoodAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (hx : IsIsolatedPoint (f.asFiber x)) :
    FiniteNeighborhoodAt f x :=
  Classical.choice (exists_etaleNeighborhood_finiteAt f x hx)

/-- The pullback of a finite neighbourhood along a further elementary étale neighbourhood is again a
finite neighbourhood. -/
@[stacks 02LK]
theorem isFiniteNeighborhoodAt_baseChange {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    (U : EtaleNeighborhood S (f x))
    (V : (pullback f U.toBase).Opens) (hV : IsFiniteNeighborhoodAt f x U V)
    (U' : EtaleNeighborhood U.scheme U.point) (hU' : U'.IsElementary) :
    IsFiniteNeighborhoodAt f x (U.comp U')
      ((pullback.map f (U'.toBase ≫ U.toBase) f U.toBase
        (𝟙 X) U'.toBase (𝟙 S) (by simp) (by simp)) ⁻¹ᵁ V) := by
  let g := pullback.map f (U'.toBase ≫ U.toBase) f U.toBase (𝟙 X) U'.toBase (𝟙 S) (by simp)
    (by simp)
  have hpb : IsPullback (g ∣_ V) ((g ⁻¹ᵁ V).ι ≫ pullback.snd f (U'.toBase ≫ U.toBase))
      (V.ι ≫ pullback.snd f U.toBase) U'.toBase :=
    (isPullback_morphismRestrict g V).paste_vert (isPullback_pullbackMap_comp f U.toBase U'.toBase)
  have hfst : (g ⁻¹ᵁ V).ι ≫ pullback.fst f (U'.toBase ≫ U.toBase) =
      g ∣_ V ≫ V.ι ≫ pullback.fst f U.toBase := by
    rw [← pullbackMap_comp_fst f U.toBase U'.toBase, ← morphismRestrict_ι_assoc]
  have : IsIso (U'.toBase.residueFieldMap U'.point) := U'.isElementary_iff.1 hU'
  obtain ⟨hfin, huniq, hpt⟩ := hV
  refine ⟨MorphismProperty.of_isPullback hpb hfin,
    existsUnique_point_of_isPullback hpb U'.point (by rwa [U'.map_point]), fun w hw ↦ ?_⟩
  obtain ⟨hx, hres⟩ := hpt ((g ∣_ V) w)
    (congr($hpb.w w).trans ((congrArg U'.toBase hw).trans U'.map_point))
  have hw' : IsIso ((g ∣_ V).residueFieldMap w) :=
    isIso_residueFieldMap_of_isPullback hpb w (hw ▸ this)
  refine ⟨congr($hfst w).trans hx, ?_⟩
  change IsIso (((g ⁻¹ᵁ V).ι ≫ pullback.fst f (U'.toBase ≫ U.toBase)).residueFieldMap w)
  rw [hfst]
  exact isIso_residueFieldMap_comp (g ∣_ V) (V.ι ≫ pullback.fst f U.toBase) w hw' hres

end DCAG.Flatness
