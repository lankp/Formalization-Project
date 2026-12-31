/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineBundleChart

/-!
# The affine charts of the projective space

The open subset $x_j \ne 0$ of the projective space over a ring $K$ is the spectrum of the
`K`-algebra that is universal for families of elements $x_i$ with $x_j = 1$.

## Main definitions

* `DCAG.RelativeProj.IsUniversalPoint`: the universal property.

## Main results

* `DCAG.RelativeProj.exists_isOpenImmersion_range_eq_coordinateOpen`: the affine charts.
* `DCAG.RelativeProj.mem_coordinateOpen_of_notMem`: the points of a chart where another coordinate
  does not vanish.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-- The `K`-algebra `B` with the elements `x` is universal for the families with $x_j = 1$: it is
the coordinate ring of the affine space of these families. -/
structure IsUniversalPoint {K B : Type u} [CommRing K] [CommRing B] {I : Type*} (j : I)
    (s : K →+* B) (x : I → B) : Prop where
  /-- The coordinate $x_j$ is `1`. -/
  x_eq : x j = 1
  /-- Every family comes from a unique ring homomorphism. -/
  univ : ∀ {C : Type u} [CommRing C] (s' : K →+* C) (x' : I → C), x' j = 1 →
    ∃! φ : B →+* C, φ.comp s = s' ∧ ∀ n, φ (x n) = x' n

/-- If every morphism with image in the open subset `U` factors uniquely through `f`, and the image
of `f` lies in `U`, then `f` is the open immersion of `U`. -/
private theorem isOpenImmersion_and_range_eq_of_existsUnique {Z P : Scheme.{u}} (f : Z ⟶ P)
    (U : P.Opens) (hf : Set.range f ⊆ U)
    (h : ∀ {T : Scheme.{u}} (g : T ⟶ P), Set.range g ⊆ U → ∃! a : T ⟶ Z, a ≫ f = g) :
    IsOpenImmersion f ∧ Set.range f = U := by
  obtain ⟨g, hg, -⟩ := h U.ι (by rw [Scheme.Opens.range_ι])
  let f' : Z ⟶ U.toScheme := IsOpenImmersion.lift U.ι f (by rwa [Scheme.Opens.range_ι])
  have hf' : f' ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : IsIso f' := ⟨g, (h f hf).unique (by rw [Category.assoc, hg, hf']) (Category.id_comp _),
    by rw [← cancel_mono U.ι, Category.assoc, hf', hg, Category.id_comp]⟩
  refine ⟨hf' ▸ inferInstance, hf.antisymm fun y hy ↦ ⟨(inv f') ⟨y, hy⟩, ?_⟩⟩
  rw [← hf']
  exact congrArg U.ι (congr($(IsIso.inv_hom_id f') (⟨y, hy⟩ : U.toScheme)))

section Chart

variable {K : Type u} [CommRing K] {I : Type u} [DecidableEq I] {j : I}
  {B : Type u} [CommRing B] {s : K →+* B} {x : I → B}

/-- A morphism to $x_j \ne 0$ factors uniquely through the morphism from the spectrum of `B` with
the coordinates `x`. -/
private theorem IsUniversalPoint.existsUnique_comp_eq (h : IsUniversalPoint j s x)
    (f : Spec (.of B) ⟶ projectiveBundle (Spec (.of K)) (freeModule (T := (Spec (.of K))) I))
    (hf : Set.range f.base ⊆ coordinateOpen (Spec (.of K)) j)
    (hfs : f ≫ projectiveBundleToBase _ _ = Spec.map (CommRingCat.ofHom s))
    (hfx : ∀ n, affineCoordinate j f hf n = (Scheme.ΓSpecIso (.of B)).inv (x n)) {T : Scheme.{u}}
    (g : T ⟶ projectiveBundle (Spec (.of K)) (freeModule (T := (Spec (.of K))) I))
    (hg : Set.range g.base ⊆ coordinateOpen (Spec (.of K)) j) :
    ∃! a : T ⟶ Spec (.of B), a ≫ f = g := by
  obtain ⟨φ, ⟨h1, h2⟩, h4⟩ := h.univ
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (g ≫ projectiveBundleToBase _ _).appTop).hom
    (affineCoordinate j g hg) (affineCoordinate_self j g hg)
  obtain ⟨a, ha, ha'⟩ := AlgebraicGeometry.existsUnique_hom_Spec φ
  have hr (a : T ⟶ Spec (.of B)) :
      Set.range (a ≫ f).base ⊆ coordinateOpen (Spec (.of K)) j := by
    rintro _ ⟨z, rfl⟩
    exact hf ⟨a.base z, rfl⟩
  have hc (a : T ⟶ Spec (.of B)) (n : I) : affineCoordinate j (a ≫ f) (hr a) n =
      ((Scheme.ΓSpecIso (.of B)).inv ≫ a.appTop) (x n) := by
    rw [affineCoordinate_comp j a f hf, hfx]
    exact (CommRingCat.comp_apply _ _ _).symm
  refine ⟨a, eq_of_affineCoordinate_eq j _ _ ?_ (hr a) hg fun n ↦ ?_, fun b hb ↦ ha' b ?_⟩
  · rw [Category.assoc, hfs]
    exact (comp_specMap_eq_iff _ _ _).2 (by rw [ha]; exact h1)
  · rw [hc, ha]
    exact h2 n
  · subst hb
    refine congrArg CommRingCat.ofHom (h4 ((Scheme.ΓSpecIso (.of B)).inv ≫ b.appTop).hom
      ⟨(comp_specMap_eq_iff _ _ _).1 ?_, fun n ↦ (hc b n).symm⟩)
    rw [Category.assoc, hfs]

/-- **The affine charts of the projective space.** If `B` with the elements `x` is universal for the
families with $x_j = 1$, then its spectrum is the open subset of the projective space on which the
`j`-th coordinate does not vanish. -/
theorem exists_isOpenImmersion_range_eq_coordinateOpen (h : IsUniversalPoint j s x) :
    ∃ (f : Spec (.of B) ⟶ projectiveBundle (Spec (.of K)) (freeModule (T := (Spec (.of K))) I))
      (hf : Set.range f.base ⊆ coordinateOpen (Spec (.of K)) j), IsOpenImmersion f ∧
        Set.range f.base = coordinateOpen (Spec (.of K)) j ∧
        f ≫ projectiveBundleToBase _ _ = Spec.map (CommRingCat.ofHom s) ∧
        ∀ n, affineCoordinate j f hf n = (Scheme.ΓSpecIso (.of B)).inv (x n) := by
  obtain ⟨f, hf, hfs, hfx⟩ := exists_affineCoordinate_eq j (Spec.map (CommRingCat.ofHom s))
    (fun n ↦ (Scheme.ΓSpecIso (.of B)).inv (x n))
    (by rw [h.x_eq]; exact map_one (Scheme.ΓSpecIso (.of B)).inv.hom)
  obtain ⟨h1, h2⟩ := isOpenImmersion_and_range_eq_of_existsUnique f _ hf
    (h.existsUnique_comp_eq f hf hfs hfx)
  exact ⟨f, hf, h1, h2, hfs, hfx⟩

end Chart

/-- A point of the spectrum of `B` is mapped into the open subset $x_n \ne 0$ of the projective
space, if the coordinate `x n` of the morphism does not lie in the corresponding prime ideal. -/
theorem mem_coordinateOpen_of_notMem {S : Scheme.{u}} {I : Type u} [DecidableEq I] {B : Type u}
    [CommRing B] {x : I → B} {j : I} (f : Spec (.of B) ⟶ projectiveBundle S (freeModule (T := S) I))
    (hf : Set.range f.base ⊆ coordinateOpen S j)
    (hx : ∀ n, affineCoordinate j f hf n = (Scheme.ΓSpecIso (.of B)).inv (x n))
    (p : PrimeSpectrum B) (n : I) (hn : x n ∉ p.asIdeal) :
    f (p : Spec (.of B)) ∈ coordinateOpen S n := by
  let L := Localization.AtPrime p.asIdeal
  let i : Spec (.of L) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B L))
  have hi : Set.range (i ≫ f).base ⊆ coordinateOpen S j := by
    rintro _ ⟨t, rfl⟩
    exact hf ⟨i t, rfl⟩
  have h : affineCoordinate j (i ≫ f) hi n =
      (Scheme.ΓSpecIso (.of L)).inv (algebraMap B L (x n)) := by
    rw [affineCoordinate_comp j i f hf hi n, hx]
    exact congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap B L))) (x n)).symm
  have hu : IsUnit (affineCoordinate j (i ≫ f) hi n) := by
    rw [h]
    exact (IsLocalization.map_units L (⟨x n, hn⟩ : p.asIdeal.primeCompl)).map
      (Scheme.ΓSpecIso (.of L)).inv.hom
  have hp : i (IsLocalRing.closedPoint L) = p :=
    IsLocalization.AtPrime.under_maximalIdeal L p.asIdeal |> PrimeSpectrum.ext
  exact range_subset_coordinateOpen_of_isUnit j (i ≫ f) hi n hu
    ⟨IsLocalRing.closedPoint L, congrArg f hp⟩

end DCAG.RelativeProj
