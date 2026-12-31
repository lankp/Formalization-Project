/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.AffineOpenCone
public import SchemeTheory.ToricSchemes.AffineOrbits
public import SchemeTheory.ToricSchemes.Sumihiro.Toric
import SchemeTheory.GroupoidSchemes.ProductOfPoints
import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.Separated
import SchemeTheory.ToricSchemes.DualConeRing
import SchemeTheory.ToricSchemes.MonoidRing

/-!
# The affine open subschemes of the orbits of a toric variety

Let `Z` be a normal toric variety over an algebraically closed field.  For an orbit `O` the points
whose orbit has `O` in its closure form an affine open subscheme $U_O$ that is stable under the
torus.  Every stable affine open subscheme that contains the torus has a closed orbit `O` in the
closure of all its orbits, so it is $U_O$.  Hence a smaller stable affine open subscheme is the set
of points where a monomial is invertible, its cone is a face, every face occurs, and the cone
determines the open subscheme.

## Main results

* `DCAG.Toric.existsUnique_forall_mem_iff_orbitSet_subset_closure`: the open subscheme $U_O$.
* `DCAG.Toric.exists_mem_forall_orbitSet_subset_closure`: the closed orbit of a stable affine open
  subscheme.
* `DCAG.Toric.isFaceOf_coneOf`: the cone of a smaller open subscheme is a face.
* `DCAG.Toric.exists_coneOf_eq_of_isFaceOf`: every face occurs.
* `DCAG.Toric.eq_of_coneOf_eq`: the cone determines the open subscheme.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, proof of Theorem 6.

## Tags

toric variety, orbit, fan, face
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {Z : Over (Spec (.of k))}
  [ModObj (splitTorus k M) Z] (i : splitTorus k M ⟶ Z) [IsToricVariety i]

/-- The torus is dense in the spectrum of $k[S]$ for a submonoid `S` of `M`. -/
private theorem isDominant_monoidSchemeMap (S : AddSubmonoid M) :
    IsDominant (monoidSchemeMap k S.subtype).left :=
  ⟨PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (AddMonoidAlgebra.mapDomainAlgHom k k S.subtype).toRingHom |>.2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1
      (AddMonoidAlgebra.mapDomain_injective Subtype.val_injective)]
    exact bot_le)⟩

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- A stable affine open subscheme `W` that contains the torus is the affine toric variety of its
cone. -/
private theorem exists_monoidScheme_hom [Infinite k] {W : Z.left.Opens} (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    ∃ j : monoidScheme k (dualMonoid (coneOf i W)) ⟶ Z, ∃ _ : IsOpenImmersion j.left,
      j.left.opensRange = W ∧ monoidSchemeMap k (dualMonoid (coneOf i W)).subtype ≫ j = i := by
  obtain ⟨j, hj, hjW, hji⟩ := exists_isOpenImmersion_spec i hW hs hT
  let S := dualMonoid (coneOf i W)
  let e : CommRingCat.of (monoidSubalgebra k S) ≅ .of (AddMonoidAlgebra k S) :=
    (monoidSubalgebraEquiv k S).symm.toRingEquiv.toCommRingCatIso
  have := isDomain_addMonoidAlgebra_addSubmonoid (k := k) S
  have : IsReduced (monoidScheme k S).left :=
    inferInstanceAs (IsReduced (Spec (.of (AddMonoidAlgebra k S))))
  have := isDominant_monoidSchemeMap (k := k) S
  have : IsIso (Spec.map e.hom) := inferInstance
  let g : (monoidScheme k S).left ⟶ Z.left := Spec.map e.hom ≫ j
  have h1 : (monoidSchemeMap k S.subtype).left ≫ g = i.left := by
    refine Eq.trans ?_ hji
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) ?_)
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (monoidSubalgebraEquiv k S).surjective x
    exact congrArg (AddMonoidAlgebra.mapDomainAlgHom k k S.subtype)
      ((monoidSubalgebraEquiv k S).symm_apply_apply y)
  have h2 : g ≫ Z.hom = (monoidScheme k S).hom := by
    refine ext_of_isDominant (monoidSchemeMap k S.subtype).left ?_
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Z.hom) h1).trans ((Over.w i).trans (Over.w _).symm)
  refine ⟨Over.homMk g h2, ?_, ?_, Over.OverMorphism.ext h1⟩
  · exact (inferInstance : IsOpenImmersion (Spec.map e.hom ≫ j))
  · exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map e.hom) j).trans hjW

attribute [local instance] coneAction

/-- A morphism from an affine toric variety that is the identity on the torus commutes with the
action of the points of the torus. -/
private theorem smul_comp {S : AddSubmonoid M} {j : monoidScheme k S ⟶ Z}
    (hj : monoidSchemeMap k S.subtype ≫ j = i) (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k S) :
    letI := monoidSchemeAction k S.subtype
    (t • x) ≫ j = t • (x ≫ j) := by
  let := monoidSchemeAction k S.subtype
  have := isDomain_addMonoidAlgebra_addSubmonoid (k := k) S
  have : IsReduced (monoidScheme k S).left :=
    inferInstanceAs (IsReduced (Spec (.of (AddMonoidAlgebra k S))))
  have := isDominant_monoidSchemeMap (k := k) S
  have : IsSeparated Z.hom := inferInstance
  have h1 : ModObj.translate (monoidScheme k S) t ≫ j = j ≫ ModObj.translate Z t := by
    refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated Z.hom
      ((Over.w _).trans (Over.w _).symm) (monoidSchemeMap k S.subtype).left ?_)
    refine congrArg (fun f : splitTorus k M ⟶ Z ↦ f.left)
      (show monoidSchemeMap k S.subtype ≫ ModObj.translate _ t ≫ j =
        monoidSchemeMap k S.subtype ≫ j ≫ ModObj.translate Z t from ?_)
    rw [reassoc_of% hj, ← mul_id_comp_eq_comp_translate, ← hj, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ j) ?_
    rw [ModObj.comp_translate, MonObj.mul_comp, Category.id_comp, Hom.mul_def, Hom.smul_def]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ) (lift_whiskerRight ..))
  have h2 {Y : Over (Spec (.of k))} [ModObj (splitTorus k M) Y]
      (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) : t • y = y ≫ ModObj.translate Y t := by
    rw [ModObj.comp_translate, toUnit_unit, Category.id_comp]
  rw [h2, h2, Category.assoc, Category.assoc, h1]

/-- The affine toric variety of the cone of `W` is of finite type. -/
private theorem locallyOfFiniteType_coneOf_hom [Infinite k] {W : Z.left.Opens}
    (hW : IsAffineOpen W) (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    LocallyOfFiniteType (monoidScheme k (dualMonoid (coneOf i W))).hom := by
  obtain ⟨t, ht⟩ := (isRationalCone_coneOf i hW hs hT).exists_family
  have := finiteType_addMonoidAlgebra k ht
  exact locallyOfFiniteType_specOverSpec

section AlgClosed

variable [IsAlgClosed k] {W W₁ : Z.left.Opens}

omit [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- A stable open subscheme that meets the closure of the orbit of `y` in the orbit of a point `x`
contains `y`. -/
theorem imagePoint_mem_of_orbitSet_subset_closure (hs : IsStable (splitTorus k M) W)
    {x y : 𝟙_ (Over (Spec (.of k))) ⟶ Z} (hx : Over.imagePoint x ∈ W)
    (h : orbitSet M x ⊆ closure (orbitSet M y)) : Over.imagePoint y ∈ W := by
  obtain ⟨_, hz, _, ⟨t, rfl⟩, rfl⟩ :=
    mem_closure_iff.1 (h ⟨x, MulAction.mem_orbit_self x, rfl⟩) W W.isOpen hx
  have h1 : t • y = y ≫ ModObj.translate Z t := by
    rw [ModObj.comp_translate, toUnit_unit, Category.id_comp]
  change Over.imagePoint (t • y) ∈ W at hz
  rw [h1] at hz
  exact (hs.translate_preimage t).le hz

omit [IsAlgClosed k] in
/-- An equivariant open immersion preserves the relation that an orbit lies in the closure of
another. -/
private theorem orbitSet_comp_subset_closure_iff {S : AddSubmonoid M} {j : monoidScheme k S ⟶ Z}
    [IsOpenImmersion j.left] (hj : monoidSchemeMap k S.subtype ≫ j = i)
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ monoidScheme k S) :
    letI := monoidSchemeAction k S.subtype
    orbitSet M (x ≫ j) ⊆ closure (orbitSet M (y ≫ j)) ↔
      orbitSet M x ⊆ closure (orbitSet M y) := by
  let := monoidSchemeAction k S.subtype
  rw [orbitSet_comp fun t ↦ smul_comp i hj t x, orbitSet_comp fun t ↦ smul_comp i hj t y,
    j.left.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_subset_iff]

omit [ModObj (splitTorus k M) Z] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The points with values in `k` of the image of an open immersion come from its source. -/
private theorem exists_comp_eq_of_imagePoint_mem {Y : Over (Spec (.of k))} (j : Y ⟶ Z)
    [IsOpenImmersion j.left] [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    {y : 𝟙_ (Over (Spec (.of k))) ⟶ Z} (hy : Over.imagePoint y ∈ j.left.opensRange) :
    ∃ x, x ≫ j = y := by
  obtain ⟨p, hp⟩ := hy
  have h1 : IsClosed ({p} : Set Y.left) := by
    rw [← j.left.isOpenEmbedding.injective.preimage_image {p}, Set.image_singleton, hp]
    exact (Over.isClosed_imagePoint y).preimage j.left.continuous
  obtain ⟨x, rfl⟩ := Over.exists_imagePoint_eq h1
  exact ⟨x, Over.imagePoint_injective hp⟩

/-- A stable affine open subscheme `W` that contains the torus has an orbit that lies in the closure
of every orbit in `W`. -/
theorem exists_mem_forall_orbitSet_subset_closure (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ Z, Over.imagePoint x ∈ W ∧
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Z, Over.imagePoint y ∈ W →
        orbitSet M x ⊆ closure (orbitSet M y) := by
  obtain ⟨j, hj, hjW, hji⟩ := exists_monoidScheme_hom i hW hs hT
  have hσ := isRationalCone_coneOf i hW hs hT
  have := locallyOfFiniteType_coneOf_hom i hW hs hT
  obtain ⟨x, hx⟩ := exists_forall_orbit_subset_closure (k := k) hσ
  refine ⟨x ≫ j, hjW.le ⟨_, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_comp_eq_of_imagePoint_mem j (hjW.ge hy)
  exact (orbitSet_comp_subset_closure_iff i hji x y).2 (hx y)

omit [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Let `s` be a function on `W` that restricts to the monomial `m`.  In the affine toric variety
$\mathrm{Spec}\,k[S]$ with image `W` the function `s` does not vanish at the points where $χ^m$ is
not zero. -/
private theorem imagePoint_comp_mem_basicOpen_iff (hW : IsAffineOpen W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W)
    [Nonempty W] {S : AddSubmonoid M} {j : monoidScheme k S ⟶ Z}
    [IsOpenImmersion j.left] (hj : monoidSchemeMap k S.subtype ≫ j = i)
    (hjW : j.left.opensRange = W) {s : Γ(Z.left, W)} {m : S}
    (h : Z.left.germToFunctionField W s = (chart i).toFunctionField (.single (m : M) 1))
    (p : Multiplicative S →* k) :
    Over.imagePoint (monoidPoint p ≫ j) ∈ Z.left.basicOpen s ↔ p (.ofAdd m) ≠ 0 := by
  let g : Spec (.of (AddMonoidAlgebra k S)) ⟶ Z.left := j.left
  have hg : ⊤ ≤ g ⁻¹ᵁ W := fun x _ ↦ hjW.le ⟨x, rfl⟩
  let φ : CommRingCat.of (AddMonoidAlgebra k S) ⟶ .of (AddMonoidAlgebra k M) :=
    CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k S.subtype).toRingHom
  have h1 : g.appSpec W hg ≫ φ = (chart i).appSpec W hT := by
    refine Spec.map_injective ((cancel_mono hW.fromSpec).1 ?_)
    rw [(chart i).specMap_appSpec_fromSpec hW hT, Spec.map_comp, Category.assoc,
      g.specMap_appSpec_fromSpec hW hg]
    exact congrArg (·.left) hj
  have h2 : g.appSpec W hg s = .single m 1 := by
    refine AddMonoidAlgebra.mapDomain_injective (f := S.subtype) Subtype.val_injective ?_
    refine congr($h1 s).trans ?_
    refine (chart i).toFunctionField_injective (((chart i).toFunctionField_appSpec hT s).trans ?_)
    exact h.trans (congrArg _ (AddMonoidAlgebra.mapDomain_single ..).symm)
  have h3 := SetLike.ext_iff.1 (g.preimage_basicOpen_eq hg s) (Over.imagePoint (monoidPoint p))
  refine h3.trans ?_
  rw [h2]
  refine mem_asIdeal_imagePoint.not.trans ?_
  simp

/-- For an orbit `O` in the stable affine open subscheme `W` the points whose orbit has `O` in its
closure are those where a function on `W` that restricts to a monomial is invertible. -/
theorem exists_mem_basicOpen_iff_orbitSet_subset_closure (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) [Nonempty W]
    {x : 𝟙_ (Over (Spec (.of k))) ⟶ Z} (hx : Over.imagePoint x ∈ W) :
    ∃ (s : Γ(Z.left, W)) (u : M),
      Z.left.germToFunctionField W s = (chart i).toFunctionField (.single u 1) ∧
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Z,
        Over.imagePoint y ∈ Z.left.basicOpen s ↔ orbitSet M x ⊆ closure (orbitSet M y) := by
  obtain ⟨j, hj, hjW, hji⟩ := exists_monoidScheme_hom i hW hs hT
  have hσ := isRationalCone_coneOf i hW hs hT
  have := locallyOfFiniteType_coneOf_hom i hW hs hT
  obtain ⟨x, rfl⟩ := exists_comp_eq_of_imagePoint_mem j (hjW.ge hx)
  obtain ⟨m, hm⟩ := exists_apply_ne_zero_iff_orbit_subset_closure hσ x
  obtain ⟨s, h1⟩ := Scheme.exists_germToFunctionField_eq_of_forall_mem_regularAt
    ((dualMonoid_coneOf i hW hs hT).le m.2)
  refine ⟨s, m, h1, fun y ↦ ?_⟩
  suffices h : Over.imagePoint y ∈ W → (Over.imagePoint y ∈ Z.left.basicOpen s ↔
      orbitSet M (x ≫ j) ⊆ closure (orbitSet M y)) from
    ⟨fun hy ↦ (h (Z.left.basicOpen_le s hy)).1 hy,
      fun hy ↦ (h (imagePoint_mem_of_orbitSet_subset_closure hs hx hy)).2 hy⟩
  intro hy
  obtain ⟨y, rfl⟩ := exists_comp_eq_of_imagePoint_mem j (hjW.ge hy)
  obtain ⟨p, rfl⟩ := monoidPoint_surjective y
  rw [orbitSet_comp_subset_closure_iff i hji, ← hm]
  exact imagePoint_comp_mem_basicOpen_iff i hW hT hji hjW h1 p

include i in
omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Open subschemes can be compared on the points with values in `k`. -/
private theorem le_of_forall_imagePoint_mem (h : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Z,
    Over.imagePoint y ∈ W → Over.imagePoint y ∈ W₁) : W ≤ W₁ := by
  have : LocallyOfFiniteType Z.hom := inferInstance
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  intro x hx
  by_contra hx'
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := (W : Set Z.left) \ W₁) ⟨x, hx, hx'⟩
    (W.isOpen.isLocallyClosed.inter W₁.isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨q, rfl⟩ := Over.exists_imagePoint_eq hyc
  exact hy.2 (h q hy.1)

/-- For an orbit `O` of a toric variety the points whose orbit has `O` in its closure form an open
subscheme $U_O$, and $U_O$ is affine, stable under the torus and contains it
([KKMS73, Ch. I, §2, proof of Theorem 6]). -/
theorem existsUnique_forall_mem_iff_orbitSet_subset_closure
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ Z) : ∃! W : Z.left.Opens,
      IsAffineOpen W ∧ IsStable (splitTorus k M) W ∧ ⊤ ≤ i.left ⁻¹ᵁ W ∧
      ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ Z,
        Over.imagePoint y ∈ W ↔ orbitSet M x ⊆ closure (orbitSet M y) := by
  obtain ⟨W, hx, hW, hs⟩ := exists_isAffineOpen_isStable_splitTorus i (Over.imagePoint x)
  have hT := top_le_preimage_of_isStable i hs fun h ↦ by simp [h] at hx
  have := nonempty_of_top_le_preimage i hT
  obtain ⟨s, u, h1, h2⟩ := exists_mem_basicOpen_iff_orbitSet_subset_closure i hW hs hT hx
  have h3 := isStable_basicOpen i hs hT h1
  refine ⟨Z.left.basicOpen s, ⟨hW.basicOpen s, h3.1, h3.2, h2⟩, fun W' ⟨_, _, _, h⟩ ↦ ?_⟩
  exact le_antisymm (le_of_forall_imagePoint_mem i fun y hy ↦ (h2 y).2 ((h y).1 hy))
    (le_of_forall_imagePoint_mem i fun y hy ↦ (h y).2 ((h2 y).1 hy))

/-- Let `W ≤ W₁` be stable affine open subschemes that contain the torus.  Then `W` is the set
of points of `W₁` where a function that restricts to a monomial is invertible. -/
theorem exists_basicOpen_eq [Nonempty W₁] (h : W ≤ W₁) (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) (hW₁ : IsAffineOpen W₁)
    (hs₁ : IsStable (splitTorus k M) W₁) (hT₁ : ⊤ ≤ i.left ⁻¹ᵁ W₁) :
    ∃ (s : Γ(Z.left, W₁)) (u : M), Z.left.basicOpen s = W ∧
      Z.left.germToFunctionField W₁ s = (chart i).toFunctionField (.single u 1) := by
  obtain ⟨x, hx, hxW⟩ := exists_mem_forall_orbitSet_subset_closure i hW hs hT
  obtain ⟨s, u, h1, h2⟩ := exists_mem_basicOpen_iff_orbitSet_subset_closure i hW₁ hs₁ hT₁ (h hx)
  exact ⟨s, u, le_antisymm
    (le_of_forall_imagePoint_mem i fun y hy ↦
      imagePoint_mem_of_orbitSet_subset_closure hs hx ((h2 y).1 hy))
    (le_of_forall_imagePoint_mem i fun y hy ↦ (h2 y).2 (hxW y hy)), h1⟩

/-- If the stable affine open subscheme `W` is covered by stable open subschemes, then `W` is
contained in one of them, namely in each one that contains a point of the closed orbit of `W`. -/
theorem exists_le_of_forall_exists_mem (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) {𝒰 : Set Z.left.Opens}
    (h𝒰 : ∀ U ∈ 𝒰, IsStable (splitTorus k M) U)
    (hcov : ∀ x ∈ W, ∃ U ∈ 𝒰, x ∈ U) : ∃ U ∈ 𝒰, W ≤ U := by
  obtain ⟨x, hx, hxW⟩ := exists_mem_forall_orbitSet_subset_closure i hW hs hT
  obtain ⟨U, hU, hxU⟩ := hcov _ hx
  exact ⟨U, hU, le_of_forall_imagePoint_mem i fun y hy ↦
    imagePoint_mem_of_orbitSet_subset_closure (h𝒰 U hU) hxU (hxW y hy)⟩

/-- Let `W ≤ W₁` be stable affine open subschemes that contain the torus.  Then the cone of `W` is a
face of the cone of `W₁`. -/
theorem isFaceOf_coneOf {W W₁ : Z.left.Opens} (h : W ≤ W₁) (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) (hW₁ : IsAffineOpen W₁)
    (hs₁ : IsStable (splitTorus k M) W₁) (hT₁ : ⊤ ≤ i.left ⁻¹ᵁ W₁) :
    (coneOf i W).IsFaceOf (coneOf i W₁) := by
  have : Nonempty W₁ := nonempty_of_top_le_preimage i hT₁
  obtain ⟨s, u, rfl, hu⟩ := exists_basicOpen_eq i h hW hs hT hW₁ hs₁ hT₁
  exact .of_forall_mem_iff (characterPairing ℝ u)
    (fun v hv ↦ hv u fun x hx ↦ hu ▸ Scheme.germToFunctionField_mem_regularAt hx s)
    fun v ↦ mem_coneOf_basicOpen_iff i hW₁ hu

/-- Every face of the cone of `W` is the cone of a stable affine open subscheme of `W` that contains
the torus. -/
theorem exists_coneOf_eq_of_isFaceOf {W : Z.left.Opens} (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W)
    {F : PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M)} (hF : F.IsFaceOf (coneOf i W)) :
    ∃ W' ≤ W, IsAffineOpen W' ∧ IsStable (splitTorus k M) W' ∧ ⊤ ≤ i.left ⁻¹ᵁ W' ∧
      coneOf i W' = F := by
  have : Nonempty W := nonempty_of_top_le_preimage i hT
  obtain ⟨m, hm, hmF⟩ :=
    (isRationalCone_coneOf i hW hs hT).exists_mem_dualMonoid_forall_mem_iff hF
  have h1 : m ∈ regularMonoid i W := (dualMonoid_coneOf i hW hs hT).le hm
  obtain ⟨s, h2⟩ := Scheme.exists_germToFunctionField_eq_of_forall_mem_regularAt h1
  have h3 := isStable_basicOpen i hs hT h2
  refine ⟨Z.left.basicOpen s, Z.left.basicOpen_le s, hW.basicOpen s, h3.1, h3.2, ?_⟩
  ext v
  rw [mem_coneOf_basicOpen_iff i hW h2, hmF]

private theorem eq_of_le_of_coneOf_eq {W W₁ : Z.left.Opens} (h : W ≤ W₁) (hW : IsAffineOpen W)
    (hs : IsStable (splitTorus k M) W) (hT : ⊤ ≤ i.left ⁻¹ᵁ W) (hW₁ : IsAffineOpen W₁)
    (hs₁ : IsStable (splitTorus k M) W₁) (hT₁ : ⊤ ≤ i.left ⁻¹ᵁ W₁)
    (hc : coneOf i W = coneOf i W₁) : W = W₁ := by
  have := nonempty_of_top_le_preimage i hT₁
  obtain ⟨s, u, rfl, hu⟩ := exists_basicOpen_eq i h hW hs hT hW₁ hs₁ hT₁
  have h1 : -u ∈ regularMonoid i W₁ := by
    rw [← dualMonoid_coneOf i hW₁ hs₁ hT₁, ← hc, dualMonoid_coneOf i hW hs hT]
    exact neg_mem_regularMonoid_basicOpen i hu
  refine le_antisymm h fun x hx ↦ (Scheme.mem_basicOpen_iff_inv_mem_regularAt hx s).2 ?_
  rw [hu, inv_toFunctionField_single]
  exact ⟨left_ne_zero_of_mul_eq_one (toFunctionField_single_mul_neg i u), h1 x hx⟩

/-- A stable affine open subscheme that contains the torus is determined by its cone. -/
theorem eq_of_coneOf_eq {W₁ W₂ : Z.left.Opens} (hW₁ : IsAffineOpen W₁)
    (hs₁ : IsStable (splitTorus k M) W₁) (hT₁ : ⊤ ≤ i.left ⁻¹ᵁ W₁) (hW₂ : IsAffineOpen W₂)
    (hs₂ : IsStable (splitTorus k M) W₂) (hT₂ : ⊤ ≤ i.left ⁻¹ᵁ W₂)
    (h : coneOf i W₁ = coneOf i W₂) : W₁ = W₂ := by
  have : IsSeparated Z.hom := inferInstance
  have h1 : IsAffineOpen (W₁ ⊓ W₂) := isAffineOpen_inf_of_isSeparated Z.hom hW₁ hW₂
  have h2 : IsStable (splitTorus k M) (W₁ ⊓ W₂) := hs₁.inf hs₂
  have h3 : ⊤ ≤ i.left ⁻¹ᵁ (W₁ ⊓ W₂) := fun x hx ↦ ⟨hT₁ hx, hT₂ hx⟩
  have h4 := coneOf_inf i hW₁ hs₁ hT₁ hW₂ hs₂ hT₂
  rw [h, inf_idem] at h4
  exact (eq_of_le_of_coneOf_eq i inf_le_left h1 h2 h3 hW₁ hs₁ hT₁ (h4.trans h.symm)).symm.trans
    (eq_of_le_of_coneOf_eq i inf_le_right h1 h2 h3 hW₂ hs₂ hT₂ h4)

end AlgClosed

end DCAG.Toric
