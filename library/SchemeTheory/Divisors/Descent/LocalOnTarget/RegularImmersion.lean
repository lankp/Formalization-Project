/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalOnTarget/RegularImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.BaseChange
public import SchemeTheory.Divisors.Independence
import SchemeTheory.Divisors.Norm.NonvanishingLocus

/-!
# Regularity of quasi-compact immersions on affine opens

For a quasi-compact morphism of schemes `j : Z ⟶ X`, the regularity conditions on the defining
ideal sheaf are conditions on affine opens: around each point of the closure of the image there is
one over which a regular family of the kind in question generates the kernel of `j`.

## Main definitions

* `AlgebraicGeometry.KerGeneratedBy`: this condition, for a predicate on finite families of
  elements of a ring.

## Main results

* `AlgebraicGeometry.mem_idealQuotientSupport_definingIdealOfHom_iff`: the support of the quotient
  by the defining ideal is the closure of the image.
* `AlgebraicGeometry.forall_isKoszulRegular_germFamily_iff`: over an affine open the germs of a
  family are regular if and only if the family is.
* `AlgebraicGeometry.isKoszulRegularIdealSheaf_iff_kerGeneratedBy`,
  `AlgebraicGeometry.isQuasiRegularIdealSheaf_iff_kerGeneratedBy`: the three conditions.

## References

* [Stacks Project, Tag 0694](https://stacks.math.columbia.edu/tag/0694)
* [Stacks Project, Tag 02KP](https://stacks.math.columbia.edu/tag/02KP)
* [Stacks Project, Tag 063D](https://stacks.math.columbia.edu/tag/063D)
* [Stacks Project, Tag 063G](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Tag 063J](https://stacks.math.columbia.edu/tag/063J)
* [Stacks Project, Tag 067P](https://stacks.math.columbia.edu/tag/067P)
* [Stacks Project, Tag 068N](https://stacks.math.columbia.edu/tag/068N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry
open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace AlgebraicGeometry

universe u

/-! ### The support of the quotient by a defining ideal sheaf -/

/-- A point lies in the support of the quotient of the structure sheaf by the defining ideal sheaf
of `j : Z ⟶ X` if and only if every open neighbourhood of it meets the image of `j`. -/
theorem mem_idealQuotientSupport_definingIdealOfHom_iff {Z X : Scheme.{u}} (j : Z ⟶ X) (x : X) :
    x ∈ idealQuotientSupport X.toLocallyRingedSpace.toRingedSpace
        (RegularIdealSheaf.definingIdealOfHom j) ↔
      x ∈ closure (Set.range j.base) := by
  refine not_iff_not.mp ?_
  rw [notMem_idealQuotientSupport_iff]
  constructor
  · rintro ⟨U, hxU, h1⟩
    have h0 : (1 : Γ(Z, j ⁻¹ᵁ U)) = 0 := by
      simpa only [map_one] using (mem_definingIdealOfHom_iff_app j U (1 : Γ(X, U))).mp h1
    have hempty : ∀ z : Z, j.base z ∉ U := fun z hz ↦
      one_ne_zero (α := Z.presheaf.stalk z)
        (by rw [← map_one (Z.presheaf.germ (j ⁻¹ᵁ U) z hz).hom, h0, map_zero])
    intro hcl
    exact (closure_minimal (s := Set.range j.base) (Set.range_subset_iff.mpr hempty)
      U.isOpen.isClosed_compl hcl) hxU
  · intro hcl
    refine ⟨⟨(closure (Set.range j.base))ᶜ, isClosed_closure.isOpen_compl⟩, hcl, ?_⟩
    have hbot : j ⁻¹ᵁ (⟨(closure (Set.range j.base))ᶜ, isClosed_closure.isOpen_compl⟩ : X.Opens)
        = ⊥ := le_antisymm (fun z hz ↦ (hz (subset_closure ⟨z, rfl⟩)).elim) bot_le
    have hsub : Subsingleton
        Γ(Z, j ⁻¹ᵁ (⟨(closure (Set.range j.base))ᶜ, isClosed_closure.isOpen_compl⟩ : X.Opens)) := by
      rw [hbot]
      infer_instance
    exact (mem_definingIdealOfHom_iff_app j _ (1 : Γ(X, _))).mpr (Subsingleton.elim _ _)

/-! ### Points of an affine open and prime ideals -/

/-- A point of an affine open lies in the zero locus of an ideal of its ring of sections exactly
when that ideal is contained in the prime ideal of the point. -/
theorem mem_zeroLocus_iff_le_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (I : Ideal Γ(X, U)) (y : U) :
    (y : X) ∈ X.zeroLocus (U := U) (I : Set Γ(X, U)) ↔ I ≤ (hU.primeIdealOf y).asIdeal := by
  simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe]
  refine ⟨fun h g hg ↦ ?_, fun h g hg hy ↦ ?_⟩
  · by_contra hgp
    exact h g hg ((hU.mem_basicOpen_iff_notMem_primeIdealOf g y).mpr hgp)
  · exact (hU.mem_basicOpen_iff_notMem_primeIdealOf g y).mp hy (h hg)

/-- Every prime ideal of the ring of sections of an affine open is the prime ideal of a point of
that open. -/
theorem exists_primeIdealOf_eq_of_isAffineOpen {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) : ∃ y : U, hU.primeIdealOf y = p :=
  (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map hU.isoSpec.hom)).2 p

/-! ### Germwise regularity over an affine open -/

/-- Germwise `Seq` over an affine open is `Seq` in the ring of sections, for a predicate `Seq` that
is stable under flat base change and holds as soon as it holds after localizing at every prime. -/
private theorem forall_seq_germFamily_iff
    (Seq : ∀ {A : Type u} [CommRing A] {r : ℕ}, (Fin r → A) → Prop)
    (hflat : ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {r : ℕ}
      (f : Fin r → R), Seq f → Seq fun j ↦ algebraMap R S (f j))
    (hloc : ∀ {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R),
      (∀ (P : Ideal R) [P.IsPrime], Seq fun j ↦ algebraMap R (Localization.AtPrime P) (f j)) →
        Seq f)
    (X : Scheme.{u}) {U : X.Opens} (hU : IsAffineOpen U) {r : ℕ} (f : Fin r → Γ(X, U)) :
    (∀ (y : X) (hy : y ∈ U), Seq (germFamily X.toLocallyRingedSpace.toRingedSpace U f y hy)) ↔
      Seq f := by
  constructor
  · intro h
    refine hloc f fun P hP ↦ ?_
    obtain ⟨z, hz⟩ := exists_primeIdealOf_eq_of_isAffineOpen hU ⟨P, hP⟩
    let _ := X.presheaf.algebra_section_stalk z
    have hz' := hU.isLocalization_stalk z
    rw [hz] at hz'
    have _ := hz'
    let e : X.presheaf.stalk z.1 ≃ₐ[Γ(X, U)] Localization.AtPrime P :=
      IsLocalization.algEquiv P.primeCompl _ _
    let _ := e.toRingEquiv.toRingHom.toAlgebra
    have _ : Module.Flat (X.presheaf.stalk z.1) (Localization.AtPrime P) :=
      Module.Flat.of_linearEquiv (M := X.presheaf.stalk z.1)
        (LinearEquiv.ofBijective
          (Algebra.linearMap (X.presheaf.stalk z.1) (Localization.AtPrime P)) e.bijective).symm
    have hmap := hflat (S := Localization.AtPrime P)
      (germFamily X.toLocallyRingedSpace.toRingedSpace U f z.1 z.2) (h z.1 z.2)
    refine (funext fun i ↦ ?_ : (fun k ↦ algebraMap (X.presheaf.stalk z.1)
      (Localization.AtPrime P) (germFamily X.toLocallyRingedSpace.toRingedSpace U f z.1 z.2 k))
        = fun k ↦ algebraMap Γ(X, U) (Localization.AtPrime P) (f k)) ▸ hmap
    change e (X.presheaf.germ U z.1 z.2 (f i)) = _
    exact e.commutes (f i)
  · intro hf y hy
    let _ := X.presheaf.algebra_section_stalk (⟨y, hy⟩ : ↥U)
    have _ := hU.isLocalization_stalk (⟨y, hy⟩ : ↥U)
    have _ : Module.Flat Γ(X, U) (X.presheaf.stalk y) :=
      IsLocalization.flat (X.presheaf.stalk y) (hU.primeIdealOf (⟨y, hy⟩ : ↥U)).asIdeal.primeCompl
    exact hflat f hf

/-- A finite family of sections over an affine open `U` is Koszul-regular in `Γ(X, U)` if and only
if its germs are Koszul-regular in every local ring of `U`. -/
theorem forall_isKoszulRegular_germFamily_iff (X : Scheme.{u}) {U : X.Opens}
    (hU : IsAffineOpen U) {r : ℕ} (f : Fin r → Γ(X, U)) :
    (∀ (y : X) (hy : y ∈ U),
        Koszul.IsKoszulRegular (germFamily X.toLocallyRingedSpace.toRingedSpace U f y hy)) ↔
      Koszul.IsKoszulRegular f :=
  forall_seq_germFamily_iff (fun f ↦ Koszul.IsKoszulRegular f)
    Koszul.isKoszulRegular_map_of_flat Koszul.isKoszulRegular_of_forall_localization_prime X hU f

/-! ### The affine-open form of the regularity conditions -/

/-- For a predicate `Seq` on finite families of elements of a commutative ring, `KerGeneratedBy Seq
j` says that around every point of the closure of the image of `j` there is an affine open on which
the kernel of `j` on sections is generated by a finite family satisfying `Seq`. -/
def KerGeneratedBy (Seq : ∀ {A : Type u} [CommRing A] {r : ℕ}, (Fin r → A) → Prop)
    {Z X : Scheme.{u}} (j : Z ⟶ X) : Prop :=
  ∀ x : X, x ∈ closure (Set.range j.base) →
    ∃ (U : X.affineOpens) (_ : x ∈ (U : Set X)) (r : ℕ) (f : Fin r → Γ(X, U.1)),
      RingHom.ker (j.app U.1).hom = Ideal.span (Set.range f) ∧ Seq f

/-- The defining ideal sheaf of a quasi-compact morphism `j` has local generators with Koszul
exactness in the degrees `D` exactly when `KerGeneratedBy Seq j` holds, provided exactness in the
degrees `D` is germwise `Seq` and germwise `Seq` over an affine open is `Seq` on sections. -/
private theorem forall_exists_isKoszulSequenceExactOn_iff_kerGeneratedBy
    (D : ℕ → Prop) (Seq : ∀ {A : Type u} [CommRing A] {r : ℕ}, (Fin r → A) → Prop)
    {Z X : Scheme.{u}} (j : Z ⟶ X) [QuasiCompact j]
    (hgerm : ∀ (U : Opens X.toLocallyRingedSpace.toRingedSpace) {r : ℕ}
      (f : Fin r → X.presheaf.obj (op U)), IsKoszulSequenceExactOn _ U f D ↔
        ∀ (y : X) (hy : y ∈ U), Seq (germFamily X.toLocallyRingedSpace.toRingedSpace U f y hy))
    (haff : ∀ {U : X.Opens}, IsAffineOpen U → ∀ {r : ℕ} (f : Fin r → Γ(X, U)),
      (∀ (y : X) (hy : y ∈ U), Seq (germFamily X.toLocallyRingedSpace.toRingedSpace U f y hy)) ↔
        Seq f) :
    (∀ x ∈ idealQuotientSupport X.toLocallyRingedSpace.toRingedSpace
        (RegularIdealSheaf.definingIdealOfHom j),
      ∃ (U : X.Opens) (_ : x ∈ U) (r : ℕ) (f : Fin r → Γ(X, U)),
        IsKoszulSequenceExactOn _ U f D ∧ IsGeneratedByOn _ (RegularIdealSheaf.definingIdealOfHom j)
          U f) ↔
      KerGeneratedBy Seq j := by
  constructor
  · intro h x hx
    obtain ⟨U₀, hxU₀, r, f, hreg, hgen⟩ :=
      h x ((mem_idealQuotientSupport_definingIdealOfHom_iff j x).mpr hx)
    obtain ⟨V, hV, hxV, hVU₀⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU₀
    refine ⟨⟨V, hV⟩, hxV, r, fun i ↦ X.presheaf.map (homOfLE hVU₀).op (f i),
      ker_app_eq_span_range j hV _ (isGeneratedByOn_of_le U₀ f hgen V hVU₀), ?_⟩
    exact (haff hV _).mp ((hgerm V _).mp (hreg.of_le V hVU₀))
  · intro h x hx
    obtain ⟨U, hxU, r, f, hker, hreg⟩ :=
      h x ((mem_idealQuotientSupport_definingIdealOfHom_iff j x).mp hx)
    exact ⟨U.1, hxU, r, f, (hgerm U.1 f).mpr ((haff U.2 f).mpr hreg),
      isGeneratedByOn_definingIdealOfHom_of_ker_app_eq_span j U.2 f hker⟩

/-- The defining ideal sheaf of a quasi-compact morphism `j` is Koszul-regular if and only if every
point of the closure of the image of `j` has an affine open neighbourhood over which a
Koszul-regular family generates the kernel of `j` on sections ([Stacks, Tag 063G]). -/
theorem isKoszulRegularIdealSheaf_iff_kerGeneratedBy {Z X : Scheme.{u}} (j : Z ⟶ X)
    [QuasiCompact j] :
    IsKoszulRegularIdealSheaf X.toLocallyRingedSpace.toRingedSpace
        (RegularIdealSheaf.definingIdealOfHom j) ↔
      KerGeneratedBy (fun f ↦ Koszul.IsKoszulRegular f) j :=
  forall_exists_isKoszulSequenceExactOn_iff_kerGeneratedBy _ _ j
    (isKoszulSequenceExactOn_iff_forall_germ_isKoszulRegular _)
    (forall_isKoszulRegular_germFamily_iff X)

/-- The defining ideal sheaf of a quasi-compact morphism `j` is quasi-regular if and only if every
point of the closure of the image of `j` has an affine open neighbourhood over which a quasi-regular
family generates the kernel of `j` on sections ([Stacks, Tag 063G]). -/
theorem isQuasiRegularIdealSheaf_iff_kerGeneratedBy {Z X : Scheme.{u}} (j : Z ⟶ X)
    [QuasiCompact j] :
    IsQuasiRegularIdealSheaf X.toLocallyRingedSpace.toRingedSpace
        (RegularIdealSheaf.definingIdealOfHom j) ↔
      KerGeneratedBy (fun {A} _ _ f ↦ RingTheory.Sequence.IsQuasiRegular A (List.ofFn f)) j := by
  rw [isQuasiRegularIdealSheaf_iff_exists_affine_generators]
  refine forall_congr' fun x ↦ ?_
  rw [mem_idealQuotientSupport_definingIdealOfHom_iff]
  refine imp_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨U, hxU, r, f, hgen, hreg⟩ ↦
      ⟨U, hxU, r, f, ker_app_eq_span_range j U.2 f hgen, hreg⟩,
    fun ⟨U, hxU, r, f, hker, hreg⟩ ↦
      ⟨U, hxU, r, f, isGeneratedByOn_definingIdealOfHom_of_ker_app_eq_span j U.2 f hker, hreg⟩⟩

/-! ### Flat stability of the three sequence conditions -/

/-- Koszul-regularity of a finite family is preserved by a flat ring homomorphism. -/
theorem isKoszulRegular_of_ringHomFlat {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : φ.Flat) {r : ℕ} (f : Fin r → A) (hf : Koszul.IsKoszulRegular f) :
    Koszul.IsKoszulRegular fun i ↦ φ (f i) := by
  let _ := φ.toAlgebra
  have _ : Module.Flat A B := hφ
  simpa only [RingHom.algebraMap_toAlgebra] using Koszul.isKoszulRegular_map_of_flat (S := B) f hf

end AlgebraicGeometry

end
