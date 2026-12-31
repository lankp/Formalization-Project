/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/EtaleLocalization/EtalePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Unramified.LocalStructure
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.FiniteFlatPullback

/-!
# Weakly associated points and étale morphisms

Let $h : U → S$ be étale and let $G$ be a quasi-coherent $\mathcal O_S$-module. A point $u$ of $U$
is weakly associated to $h^*G$ if and only if $h(u)$ is weakly associated to $G$.

## Main results

* `AlgebraicGeometry.isWeaklyAssociatedPoint_pullback_iff_of_etale`

## References

* [Stacks Project, Tag 05FP](https://stacks.math.columbia.edu/tag/05FP)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For every quasi-coherent module `G` on `Y`, a point is weakly associated to `h^* G` if and only
if its image is weakly associated to `G`. -/
private def PullbackWeakAssoc {X Y : Scheme.{u}} (h : X ⟶ Y) : Prop :=
  ∀ (G : Y.Modules) [G.IsQuasicoherent] (x : X),
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback h).obj G) x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G (h.base x)

/-- `PullbackWeakAssoc` passes to the composite with an open immersion on the left. -/
private theorem pullbackWeakAssoc_comp_open_first {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (g : Y ⟶ Z) (hg : PullbackWeakAssoc g) :
    PullbackWeakAssoc (f ≫ g) := by
  intro G _ x
  let G' := (Scheme.Modules.pullback g).obj G
  have h₁ := (isWeaklyAssociatedPoint_iff_of_iso
    ((Scheme.Modules.pullbackComp f g).app G) x).symm
  change DCAG.Divisors.IsWeaklyAssociatedPoint
      ((Scheme.Modules.pullback (f ≫ g)).obj G) x ↔
    DCAG.Divisors.IsWeaklyAssociatedPoint G (g.base (f.base x))
  exact h₁.trans ((isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion f G' x).trans
    (hg G (f.base x)))

/-- The spectrum of a standard étale algebra maps to the base through an open immersion followed by
a finite flat morphism. -/
private theorem standardEtalePair_factors_open_finiteFlat
    (R : Type u) [CommRing R] (P : StandardEtalePair R) :
    ∃ (T : Scheme.{u}) (j : Spec (.of P.Ring) ⟶ T) (g : T ⟶ Spec (.of R)),
      IsOpenImmersion j ∧ IsFinite g ∧ Flat g ∧
        Spec.map (CommRingCat.ofHom (algebraMap R P.Ring)) = j ≫ g := by
  let A := AdjoinRoot P.f
  let B := Localization.Away (AdjoinRoot.mk P.f P.g)
  let T : Scheme.{u} := Spec (.of A)
  let g : T ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let j : Spec (.of P.Ring) ⟶ T :=
    (Scheme.Spec.mapIso P.equivAwayAdjoinRoot.toCommRingCatIso.op).symm.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsFinite g := by
    rw [show g = Spec.map (CommRingCat.ofHom (algebraMap R A)) from rfl, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr P.monic_f.finite_adjoinRoot
  have : Flat g := by
    rw [show g = Spec.map (CommRingCat.ofHom (algebraMap R A)) from rfl, Flat.SpecMap_iff]
    have := P.monic_f.free_adjoinRoot
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  refine ⟨T, j, g, ?_, inferInstance, inferInstance, ?_⟩
  · dsimp [j]
    infer_instance
  · dsimp [j, g]
    simp only [← Spec.map_comp]
    congr 1
    ext r
    change algebraMap R P.Ring r =
      P.equivAwayAdjoinRoot.symm (algebraMap A B (algebraMap R A r))
    rw [← IsScalarTower.algebraMap_apply R A B]
    exact (P.equivAwayAdjoinRoot.symm.commutes r).symm

/-- The main theorem for the spectrum of the ring of a standard étale pair. -/
private theorem isWeaklyAssociatedPoint_pullback_standardEtalePair_iff
    (R : Type u) [CommRing R] (P : StandardEtalePair R)
    (G : (Spec (.of R)).Modules) [G.IsQuasicoherent] (x : Spec (.of P.Ring)) :
    DCAG.Divisors.IsWeaklyAssociatedPoint
        ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap R P.Ring)))).obj G) x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G
        ((Spec.map (CommRingCat.ofHom (algebraMap R P.Ring))).base x) := by
  obtain ⟨T, j, g, _, _, _, h⟩ := standardEtalePair_factors_open_finiteFlat R P
  rw [h]
  exact pullbackWeakAssoc_comp_open_first j g
    (fun G _ x => isWeaklyAssociatedPoint_pullback_iff_of_finite_flat g G x) G x

/-- `PullbackWeakAssoc` passes to the composite with an open immersion on the right. -/
private theorem pullbackWeakAssoc_comp_open_second {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion g] (hf : PullbackWeakAssoc f) :
    PullbackWeakAssoc (f ≫ g) := by
  intro G _ x
  let G' := (Scheme.Modules.pullback g).obj G
  have : G'.IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g G
  have h₁ := (isWeaklyAssociatedPoint_iff_of_iso
    ((Scheme.Modules.pullbackComp f g).app G) x).symm
  change DCAG.Divisors.IsWeaklyAssociatedPoint
      ((Scheme.Modules.pullback (f ≫ g)).obj G) x ↔
    DCAG.Divisors.IsWeaklyAssociatedPoint G (g.base (f.base x))
  exact h₁.trans ((hf G' x).trans
    (isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion g G (f.base x)))

/-- If `PullbackWeakAssoc` holds for `j ≫ h` with an open immersion `j`, then its statement holds
for `h` at the points of the image of `j`. -/
private theorem isWeaklyAssociatedPoint_pullback_iff_of_comp_isOpenImmersion
    {W X Y : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j] (h : X ⟶ Y)
    (hjh : PullbackWeakAssoc (j ≫ h)) (G : Y.Modules) [G.IsQuasicoherent] (y : W) :
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback h).obj G) (j.base y) ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G (h.base (j.base y)) :=
  (isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion j _ y).symm.trans
    ((isWeaklyAssociatedPoint_iff_of_iso ((Scheme.Modules.pullbackComp j h).app G) y).trans
      (hjh G y))

/-- `PullbackWeakAssoc` holds for the spectrum of a standard étale algebra. -/
private theorem pullbackWeakAssoc_isStandardEtale_affine
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsStandardEtale R A] :
    PullbackWeakAssoc (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  let P : StandardEtalePresentation R A :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let e : Spec (.of A) ≅ Spec (.of P.P.Ring) :=
    (Scheme.Spec.mapIso P.equivRing.toCommRingCatIso.op).symm
  have hstd : PullbackWeakAssoc
      (Spec.map (CommRingCat.ofHom (algebraMap R P.P.Ring))) := by
    intro G _ x
    exact isWeaklyAssociatedPoint_pullback_standardEtalePair_iff R P.P G x
  have hfac : Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R P.P.Ring)) := by
    dsimp [e]
    rw [← Spec.map_comp]
    congr 1
    ext r
    change algebraMap R A r = P.equivRing.symm (algebraMap R P.P.Ring r)
    exact (P.equivRing.symm.commutes r).symm
  rw [hfac]
  exact pullbackWeakAssoc_comp_open_first e.hom _ hstd

/-- `PullbackWeakAssoc` holds for the spectrum of an étale algebra. -/
private theorem pullbackWeakAssoc_etale_affine
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    PullbackWeakAssoc (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
  intro G _ x
  let h : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨g, hg, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (S := A) x.asIdeal
  have : Algebra.IsStandardEtale R (Localization.Away g) := hstd
  let j : Spec (.of (Localization.Away g)) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g)))
  have hxj : x ∈ j.opensRange :=
    (Scheme.Hom.opensRange_localizationAway (R := .of A) g).symm ▸ hg
  obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hxj
  have hk : j ≫ h = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) := by
    dsimp [j, h]
    rw [← Spec.map_comp]
    congr 1
  have hstd' : PullbackWeakAssoc (j ≫ h) := by
    rw [hk]
    exact pullbackWeakAssoc_isStandardEtale_affine R (Localization.Away g)
  rw [← hy]
  exact isWeaklyAssociatedPoint_pullback_iff_of_comp_isOpenImmersion j h hstd' G y

/-- `PullbackWeakAssoc` holds for étale morphisms of affine schemes. -/
private theorem pullbackWeakAssoc_of_isAffine
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (h : X ⟶ Y) [Etale h] :
    PullbackWeakAssoc h := by
  let : Algebra Γ(Y, ⊤) Γ(X, ⊤) := h.appTop.hom.toAlgebra
  have hring : h.appTop.hom.Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).1 inferInstance
  have : Algebra.Etale Γ(Y, ⊤) Γ(X, ⊤) := hring.toAlgebra
  have hmid : PullbackWeakAssoc (Spec.map h.appTop) :=
    pullbackWeakAssoc_etale_affine Γ(Y, ⊤) Γ(X, ⊤)
  have heq : h = (X.isoSpec.hom ≫ Spec.map h.appTop) ≫ Y.isoSpec.inv := by
    rw [← cancel_mono Y.isoSpec.hom]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      (Scheme.isoSpec_hom_naturality h).symm
  rw [heq]
  exact pullbackWeakAssoc_comp_open_second _ _
    (pullbackWeakAssoc_comp_open_first X.isoSpec.hom _ hmid)

/-- `PullbackWeakAssoc` holds for étale morphisms. -/
private theorem pullbackWeakAssoc_etale
    {X Y : Scheme.{u}} (h : X ⟶ Y) [Etale h] : PullbackWeakAssoc h := by
  intro G _ x
  obtain ⟨V, hV, hxV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show h.base x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨U, hU, hxU, e⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ h ⁻¹ᵁ V from hxV)
  let k : U.toScheme ⟶ V.toScheme := h.resLE V U e
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : Etale k := by
    change Etale (h.resLE V U e)
    exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).2
      ((RingHom.Etale.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso h V U e)).2
        (h.etale_appLE hV hU e))
  have hfac : U.ι ≫ h = k ≫ V.ι := (Scheme.Hom.resLE_comp_ι h e).symm
  have hU' : PullbackWeakAssoc (U.ι ≫ h) := by
    rw [hfac]
    exact pullbackWeakAssoc_comp_open_second k V.ι (pullbackWeakAssoc_of_isAffine k)
  exact isWeaklyAssociatedPoint_pullback_iff_of_comp_isOpenImmersion U.ι h hU' G ⟨x, hxU⟩

/-- Let `h : U ⟶ S` be étale. A point `x` is weakly associated to the inverse image of a
quasi-coherent module if and only if `h x` is weakly associated to the module. -/
@[stacks 05FP]
lemma isWeaklyAssociatedPoint_pullback_iff_of_etale
    {U S : Scheme.{u}} (h : U ⟶ S) [Etale h]
    (G : S.Modules) [G.IsQuasicoherent] (x : U) :
    DCAG.Divisors.IsWeaklyAssociatedPoint ((Scheme.Modules.pullback h).obj G) x ↔
      DCAG.Divisors.IsWeaklyAssociatedPoint G (h.base x) :=
  pullbackWeakAssoc_etale h G x

end AlgebraicGeometry

end
