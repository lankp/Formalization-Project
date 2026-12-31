/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/Model.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import SchemeTheory.LimitsOfSchemes.Chart

/-!
# A charted subalgebra is an open model, and its image is the union of the charted standard opens

Let `f : W ⟶ Spec R` be an open immersion and let `r : Fin n → R` be a finite family whose standard
opens lie inside the image of `f` and cover it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- A subalgebra of finite type over the integers that contains a finite family and, at every member
of it, has the same localization as the ring. -/
structure IsChartedSubalgebra (A : Subalgebra ℤ R) {n : ℕ} (r : Fin n → R) : Prop where
  /-- The subalgebra is of finite type over the integers. -/
  fg : A.FG
  /-- Every member of the family lies in the subalgebra. -/
  mem : ∀ l, r l ∈ A
  /-- At every member of the family the two localizations agree. -/
  numerators : ∀ l, HasAwayNumerators A (r l)

variable {W : Scheme.{u}} {f : W ⟶ Spec (.of R)} [IsOpenImmersion f] {n : ℕ} {r : Fin n → R}
  {A : Subalgebra ℤ R}

/-- The standard open of a member of the family inside `Spec A` has the standard open of the same
element inside `Spec R` as its inverse image. -/
lemma IsChartedSubalgebra.preimage_basicOpen (h : IsChartedSubalgebra A r) (l : Fin n) :
    Spec.map (CommRingCat.ofHom (A.val : A →+* R)) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (⟨r l, h.mem l⟩ : A) : (Spec (.of A)).Opens) =
      (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) :=
  SpecMap_preimage_basicOpen _ _

/-- A point lies in the standard open of a member of the family in `Spec R` iff its image lies in
the standard open of the same element in `Spec A`. -/
private lemma IsChartedSubalgebra.mem_basicOpen_iff (h : IsChartedSubalgebra A r) (l : Fin n)
    {z : Spec (.of R)} :
    z ∈ (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ↔
      Spec.map (CommRingCat.ofHom (A.val : A →+* R)) z ∈
        (PrimeSpectrum.basicOpen (⟨r l, h.mem l⟩ : A) : (Spec (.of A)).Opens) :=
  (SetLike.ext_iff.mp (h.preimage_basicOpen l) z).symm

/-- The inclusion of a standard open lying inside the image of `f`, lifted through `f`. -/
noncomputable def chartLift (f : W ⟶ Spec (.of R)) [IsOpenImmersion f] {n : ℕ} {r : Fin n → R}
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (l : Fin n) :
    Scheme.Opens.toScheme (X := Spec (.of R)) (PrimeSpectrum.basicOpen (r l)) ⟶ W :=
  IsOpenImmersion.lift f (Scheme.Opens.ι _) (by
    rintro y ⟨z, rfl⟩
    exact hrU l z.2)

/-- A lifted chart followed by `f` is the inclusion of the standard open `D(r l)` into `Spec R`. -/
lemma chartLift_comp (f : W ⟶ Spec (.of R)) [IsOpenImmersion f] {n : ℕ} {r : Fin n → R}
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (l : Fin n) :
    chartLift f hrU l ≫ f =
      Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen (r l)) :=
  IsOpenImmersion.lift_fac _ _ _

/-- A lifted chart is an open immersion. -/
instance isOpenImmersion_chartLift (f : W ⟶ Spec (.of R)) [IsOpenImmersion f] {n : ℕ}
    {r : Fin n → R}
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (l : Fin n) : IsOpenImmersion (chartLift f hrU l) := by
  have hι : IsOpenImmersion (Scheme.Opens.ι (X := Spec (.of R))
      (PrimeSpectrum.basicOpen (r l))) := by
    rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R)]
    infer_instance
  have h : IsOpenImmersion (chartLift f hrU l ≫ f) := by
    rw [chartLift_comp]
    exact hι
  exact IsOpenImmersion.of_comp _ f

/-- A lifted chart composed with the canonical factorization is the composite
`D(r l) ⟶ Spec R ⟶ Spec A` of `AlgebraicGeometry.basicOpen_ι_comp_SpecMap_eq`. -/
lemma chartLift_comp_SpecMap_val (A : Subalgebra ℤ R) (f : W ⟶ Spec (.of R)) [IsOpenImmersion f]
    {n : ℕ} {r : Fin n → R}
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (l : Fin n) :
    chartLift f hrU l ≫ f ≫ Spec.map (CommRingCat.ofHom (A.val : A →+* R)) =
      Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen (r l)) ≫
        Spec.map (CommRingCat.ofHom (A.val : A →+* R)) := by
  rw [← Category.assoc, chartLift_comp]

/-- For a charted subalgebra `A`, a lifted chart followed by `f` and the canonical map
`Spec R ⟶ Spec A` is an open immersion. -/
lemma IsChartedSubalgebra.isOpenImmersion_chartLift_comp (h : IsChartedSubalgebra A r)
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (l : Fin n) :
    IsOpenImmersion (chartLift f hrU l ≫ f ≫
      Spec.map (CommRingCat.ofHom (A.val : A →+* R))) := by
  rw [chartLift_comp_SpecMap_val]
  exact (h.numerators l).isOpenImmersion_basicOpen_ι_comp_SpecMap_val (h.mem l)

/-- Each point of `W` is carried by `f` into one of the charted standard opens. -/
lemma exists_mem_basicOpen (f : W ⟶ Spec (.of R)) [IsOpenImmersion f] {n : ℕ} {r : Fin n → R}
    (hcover : f.opensRange ≤ ⨆ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens))
    (x : W) :
    ∃ l, f x ∈ (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) :=
  Opens.mem_iSup.mp (hcover (Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩))

/-- The map `W ⟶ Spec A` for a charted subalgebra `A` is injective. -/
lemma IsChartedSubalgebra.injective_comp_SpecMap_val (h : IsChartedSubalgebra A r)
    (hcover : f.opensRange ≤ ⨆ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens)) :
    Function.Injective (f ≫ Spec.map (CommRingCat.ofHom (A.val : A →+* R))) := by
  intro x y hxy
  obtain ⟨l, hxl⟩ := exists_mem_basicOpen f hcover x
  have hgxy : Spec.map (CommRingCat.ofHom (A.val : A →+* R)) (f x) =
      Spec.map (CommRingCat.ofHom (A.val : A →+* R)) (f y) := hxy
  have hyl : f y ∈ (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) := by
    refine (h.mem_basicOpen_iff l).mpr ?_
    rw [← hgxy]
    exact (h.mem_basicOpen_iff l).mp hxl
  have hoi := (h.numerators l).isOpenImmersion_basicOpen_ι_comp_SpecMap_val (h.mem l)
  have hpq : (⟨f x, hxl⟩ : Scheme.Opens.toScheme (X := Spec (.of R))
      (PrimeSpectrum.basicOpen (r l))) = ⟨f y, hyl⟩ :=
    (Scheme.Hom.isOpenEmbedding (Scheme.Opens.ι (X := Spec (.of R))
      (PrimeSpectrum.basicOpen (r l)) ≫
      Spec.map (CommRingCat.ofHom (A.val : A →+* R)))).injective hgxy
  exact f.isOpenEmbedding.injective (congrArg Subtype.val hpq)

/-- The map `W ⟶ Spec A` for a charted subalgebra `A` is an open immersion. -/
lemma IsChartedSubalgebra.isOpenImmersion_comp_SpecMap_val (h : IsChartedSubalgebra A r)
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (hcover : f.opensRange ≤ ⨆ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens)) :
    IsOpenImmersion (f ≫ Spec.map (CommRingCat.ofHom (A.val : A →+* R))) := by
  refine IsOpenImmersion.of_forall_source_exists _
    (h.injective_comp_SpecMap_val hcover) fun x ↦ ?_
  obtain ⟨l, hxl⟩ := exists_mem_basicOpen f hcover x
  refine ⟨_, chartLift f hrU l, inferInstance, ?_, h.isOpenImmersion_chartLift_comp hrU l⟩
  refine Scheme.Hom.mem_opensRange.mpr ⟨⟨f x, hxl⟩, ?_⟩
  refine f.isOpenEmbedding.injective ?_
  exact congrArg (fun k : Scheme.Opens.toScheme (X := Spec (.of R))
    (PrimeSpectrum.basicOpen (r l)) ⟶ Spec (.of R) ↦ k ⟨f x, hxl⟩) (chartLift_comp f hrU l)

/-- The image of `W ⟶ Spec A` for a charted subalgebra `A` is the union of the standard opens of the
charting family. -/
theorem IsChartedSubalgebra.opensRange_comp_SpecMap_val (h : IsChartedSubalgebra A r)
    (hrU : ∀ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens) ≤ f.opensRange)
    (hcover : f.opensRange ≤ ⨆ l, (PrimeSpectrum.basicOpen (r l) : (Spec (.of R)).Opens)) :
    haveI := h.isOpenImmersion_comp_SpecMap_val hrU hcover
    (f ≫ Spec.map (CommRingCat.ofHom (A.val : A →+* R))).opensRange =
      (⨆ l, PrimeSpectrum.basicOpen (⟨r l, h.mem l⟩ : A) : (Spec (.of A)).Opens) := by
  have hg := h.isOpenImmersion_comp_SpecMap_val hrU hcover
  refine le_antisymm (fun y hy ↦ ?_) (iSup_le fun l y hy ↦ ?_)
  · obtain ⟨x, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
    obtain ⟨l, hxl⟩ := exists_mem_basicOpen f hcover x
    exact Opens.mem_iSup.mpr ⟨l, (h.mem_basicOpen_iff l).mp hxl⟩
  · have himg := (h.numerators l).opensRange_basicOpen_ι_comp_SpecMap_val (h.mem l)
    have hoi := (h.numerators l).isOpenImmersion_basicOpen_ι_comp_SpecMap_val (h.mem l)
    rw [← himg] at hy
    obtain ⟨z, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
    refine Scheme.Hom.mem_opensRange.mpr ⟨chartLift f hrU l z, ?_⟩
    exact congrArg (fun k : Scheme.Opens.toScheme (X := Spec (.of R))
      (PrimeSpectrum.basicOpen (r l)) ⟶ Spec (.of A) ↦ k z)
      (chartLift_comp_SpecMap_val A f hrU l)

end AlgebraicGeometry
