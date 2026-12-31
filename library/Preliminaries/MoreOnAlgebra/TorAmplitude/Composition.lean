/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle

/-!
# Tor amplitudes add under derived tensor product

Let `A → B` be a map of commutative rings and let `K`, `L` be complexes of `B`-modules. If `K` has
Tor amplitude in `[a, b]` over `B` and `L`, read as a complex of `A`-modules, has Tor amplitude in
`[c, d]` over `A`, then `K ⊗_B^L L`, read as a complex of `A`-modules, has Tor amplitude in `[a + c,
b + d]` over `A`. This is Stacks 0B66.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitudeIn_derivedTensor`: the Stacks 0B66 statement,
  universally quantified over the certified derived tensor bifunctor.

## References

* [Stacks Project, Tag 0B66](https://stacks.math.columbia.edu/tag/0B66)
* [Stacks Project, Tag 066K](https://stacks.math.columbia.edu/tag/066K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

namespace DCAG.TorAmplitude

universe u v

attribute [local instance] HasDerivedCategory.standard

section

/-! ### Tor amplitude against a certified derived tensor bifunctor -/

section Certificate

variable {R : Type u} [CommRing R]

/-- The family of exact functors `- ⊗ᴸ M[0]`, `M` an `R`-module, determined by a certified derived
tensor bifunctor: tensoring on the right by the module placed in degree zero, which commutes with
the shift and is triangulated because the bifunctor is exact in its first variable. -/
noncomputable def derivedTensoringOfCertified
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct R) :
      DCAG.TorAmplitudeTriangle.DerivedTensoring R where
  derTensor M := T.tensor.flip.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)
  commShift _ := T.commShiftLeft _
  isTriangulated _ := T.exact_left _

/-- For a certified derived tensor bifunctor, Tor amplitude for the family of functors
`derivedTensoringOfCertified` is `DCAG.TorAmplitude.HasTorAmplitude` for the bifunctor. The two
differ only in how the excluded degrees are written. -/
theorem hasTorAmplitudeIn_iff_hasTorAmplitude
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct R)
    (comparison : ∀ N : ModuleCat.{u} R,
      DerivedCategory.Q ⋙ T.tensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} R,
      (T.tensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)).IsLeftDerivedFunctor
          (comparison N)
          (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ) :
    DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn (derivedTensoringOfCertified T) K a b ↔
      HasTorAmplitude T.tensor comparison isLeftDerived K a b := by
  refine ⟨fun h M i hi ↦ ?_, fun h M i hi ↦ ?_⟩ <;>
    exact h M i (by simpa only [Set.mem_Icc, not_and_or, not_le] using hi)

/-- At a K-flat complex `E`, the cohomology of the certified derived tensor product with a module
`M` placed in degree zero is the cohomology of `E ⊗ P` for any bounded above resolution `P` of `M`
by projective modules: `P` is K-flat, so the bifunctor's K-flat comparison applies to the pair
`(E, P)`. -/
private theorem isZero_derivedTensor_iff_tensorResolution_of_kFlat
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct R)
    (E : CochainComplex (ModuleCat.{u} R) ℤ) (hE : E.KFlat) (M : ModuleCat.{u} R)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (π : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)
    (hPLE : P.IsStrictlyLE m) (hPproj : ∀ n : ℤ, Projective (P.X n)) (hπ : QuasiIso π) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        ((T.tensor.obj (DerivedCategory.Q.obj E)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M))) ↔
      IsZero (((tensorLeft E).obj P).homology i) := by
  have := hPLE
  have := hπ
  have hPKF : P.KFlat := kFlat_of_isStrictlyLE_projective P m hPproj
  let eM : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) :=
    (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app M
  let eP : DerivedCategory.Q.obj P ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M :=
    asIso (DerivedCategory.Q.map π) ≪≫ eM.symm
  let iso : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        ((T.tensor.obj (DerivedCategory.Q.obj E)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)) ≅
      ((tensorLeft E).obj P).homology i :=
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
        (((T.tensor.obj (DerivedCategory.Q.obj E)).mapIso eP).symm ≪≫
          T.comparison E P hE hPKF) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app ((tensorLeft E).obj P)
  exact ⟨fun h ↦ h.of_iso iso.symm, fun h ↦ h.of_iso iso⟩

/-- The same statement at an arbitrary complex `X`: replace `X` by a K-flat resolution, which
changes neither side, since `P` is K-flat so tensoring by it inverts quasi-isomorphisms. -/
private theorem isZero_derivedTensor_iff_tensorResolution
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct R)
    (X : CochainComplex (ModuleCat.{u} R) ℤ) (M : ModuleCat.{u} R)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (π : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M)
    (hPLE : P.IsStrictlyLE m) (hPproj : ∀ n : ℤ, Projective (P.X n)) (hπ : QuasiIso π) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        ((T.tensor.obj (DerivedCategory.Q.obj X)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M))) ↔
      IsZero (((tensorLeft X).obj P).homology i) := by
  have := hPLE
  have hPKF : P.KFlat := kFlat_of_isStrictlyLE_projective P m hPproj
  obtain ⟨G, p, hGlarge, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} X
  have hG : G.KFlat := hGlarge
  have := hp
  have hq : QuasiIso ((tensorRight P).map p) := quasiIso_tensorRight_map hPKF p
  have := hq
  have eL : ((tensorLeft G).obj P).homology i ≅ ((tensorLeft X).obj P).homology i :=
    have : IsIso (HomologicalComplex.homologyMap ((tensorRight P).map p) i) :=
      (quasiIsoAt_iff_isIso_homologyMap _ i).mp (hq.quasiIsoAt i)
    asIso (HomologicalComplex.homologyMap ((tensorRight P).map p) i)
  have eD : (T.tensor.obj (DerivedCategory.Q.obj G)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ≅
      (T.tensor.obj (DerivedCategory.Q.obj X)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) :=
    (T.tensor.mapIso (asIso (DerivedCategory.Q.map p))).app _
  rw [← eL.isZero_iff,
    ← isZero_derivedTensor_iff_tensorResolution_of_kFlat T G hG M P m π hPLE hPproj hπ i,
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso eD).isZero_iff]

/-- The intermediate form of the Tor-amplitude condition used below: for every module `M` and
every bounded above resolution `P ⟶ M[0]` of it by projective modules, the cohomology of `X ⊗ P`
vanishes outside `[a, b]`. -/
private def HasResolvedTorAmplitude (X : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) : Prop :=
  ∀ (M : ModuleCat.{u} R) (P : CochainComplex (ModuleCat.{u} R) ℤ) (m : ℤ)
    (π : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M),
    P.IsStrictlyLE m → (∀ n : ℤ, Projective (P.X n)) → QuasiIso π →
      ∀ i : ℤ, (i < a ∨ b < i) → IsZero (((tensorLeft X).obj P).homology i)

/-- Tor amplitude against a certified derived tensor bifunctor is the resolution-computed
condition. -/
private lemma hasTorAmplitudeIn_iff_resolved
    (T : CochainComplex.DerivedTensor.DerivedTensorProduct R)
    (X : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ) :
    DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn (derivedTensoringOfCertified T)
      (DerivedCategory.Q.obj X) a b ↔
      HasResolvedTorAmplitude X a b := by
  constructor
  · intro h M P m π hPLE hPproj hπ i hi
    exact (isZero_derivedTensor_iff_tensorResolution T X M P m π hPLE hPproj hπ i).mp (h M i hi)
  · intro h M i hi
    obtain ⟨P, m, π, hPLE, hPproj, hπ⟩ :=
      exists_projective_resolution ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) 0
    exact (isZero_derivedTensor_iff_tensorResolution T X M P m π hPLE hPproj hπ i).mpr
      (h M P m π hPLE hPproj hπ i hi)

end Certificate

/-! ### Cohomological support of the total complex of a bicomplex -/

section Bicomplex

variable {C : Type u} [Category* C] [Abelian C]

/-- A bicomplex whose columns vanish outside `[a, b]` has, in each total degree, only finitely
many nonzero terms on the antidiagonal. -/
private lemma finite_antidiagonal_of_horizontal_bounds
    (Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a b n : ℤ)
    (hlo : ∀ p, p < a → IsZero (Z.X p)) (hhi : ∀ p, b < p → IsZero (Z.X p)) :
    {pq : ℤ × ℤ | ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) pq = n ∧ ¬ IsZero ((Z.X pq.1).X pq.2)}.Finite := by
  refine Set.Finite.subset ((Set.finite_Icc a b).image (fun p ↦ (p, n - p))) ?_
  rintro ⟨p, q⟩ ⟨hpq, hz⟩
  have hpq' : p + q = n := hpq
  have hv : IsZero (Z.X p) → False := fun h ↦
    hz (Functor.map_isZero (HomologicalComplex.eval C (ComplexShape.up ℤ) q) h)
  have hpa : a ≤ p := by
    by_contra h
    exact hv (hlo p (by lia))
  have hpb : p ≤ b := by
    by_contra h
    exact hv (hhi p (by lia))
  refine ⟨p, ⟨hpa, hpb⟩, ?_⟩
  have hq : n - p = q := by lia
  simp [hq]

/-- A bicomplex whose columns vanish outside `[a, b]` has a total complex. -/
private lemma hasTotal_of_horizontal_bounds
    (Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a b : ℤ)
    (hlo : ∀ p, p < a → IsZero (Z.X p)) (hhi : ∀ p, b < p → IsZero (Z.X p)) :
    Z.HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_finite _ _
    (finite_antidiagonal_of_horizontal_bounds Z a b · hlo hhi)

/-- The total complex of the bicomplex with the single column `W` in position `a` is `W` shifted
by `-a`, so its cohomology starts in degree `a + c` when that of `W` starts in degree `c`. -/
private lemma singleColumn_isGE (W : CochainComplex C ℤ) (a c : ℤ) [W.IsGE c]
    [(DCAG.TotalComplexQuasiIso.singleColumn W a).HasTotal (ComplexShape.up ℤ)] :
    CochainComplex.IsGE
      ((DCAG.TotalComplexQuasiIso.singleColumn W a).total (ComplexShape.up ℤ)) (a + c) := by
  have := DCAG.TotalComplexQuasiIso.isIso_totalSingleColumnUnit W a
  have hs : (W⟦-a⟧).IsGE (a + c) := W.isGE_shift c (-a) (a + c) (by lia)
  have := hs
  exact CochainComplex.isGE_of_iso
    (asIso (DCAG.TotalComplexQuasiIso.totalSingleColumnUnit W a)) (a + c)

/-- Dually, the cohomology of the total complex of a single column in position `a` ends in degree
`a + d` when that of the column ends in degree `d`. -/
private lemma singleColumn_isLE (W : CochainComplex C ℤ) (a d : ℤ) [W.IsLE d]
    [(DCAG.TotalComplexQuasiIso.singleColumn W a).HasTotal (ComplexShape.up ℤ)] :
    CochainComplex.IsLE
      ((DCAG.TotalComplexQuasiIso.singleColumn W a).total (ComplexShape.up ℤ)) (a + d) := by
  have := DCAG.TotalComplexQuasiIso.isIso_totalSingleColumnUnit W a
  have hs : (W⟦-a⟧).IsLE (a + d) := W.isLE_shift d (-a) (a + d) (by lia)
  have := hs
  exact CochainComplex.isLE_of_iso
    (asIso (DCAG.TotalComplexQuasiIso.totalSingleColumnUnit W a)) (a + d)

/-- In a short exact sequence of complexes, a lower bound on the cohomology of the outer terms is
a lower bound on the cohomology of the middle term. -/
private lemma middle_isGE_of_shortExact (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) [S.X₁.IsGE n] [S.X₃.IsGE n] : S.X₂.IsGE n := by
  rw [CochainComplex.isGE_iff]
  intro i hi
  exact hS.exactAt_X₂ i (S.X₁.exactAt_of_isGE n i hi) (S.X₃.exactAt_of_isGE n i hi)

/-- In a short exact sequence of complexes, an upper bound on the cohomology of the outer terms is
an upper bound on the cohomology of the middle term. -/
private lemma middle_isLE_of_shortExact (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) [S.X₁.IsLE n] [S.X₃.IsLE n] : S.X₂.IsLE n := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  exact hS.exactAt_X₂ i (S.X₁.exactAt_of_isLE n i hi) (S.X₃.exactAt_of_isLE n i hi)

/-- The total complex of a bicomplex all of whose columns vanish vanishes degreewise. -/
private lemma isZero_total_X_of_zero_columns
    (Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [Z.HasTotal (ComplexShape.up ℤ)] (h : ∀ p, IsZero (Z.X p)) (n : ℤ) :
    IsZero ((Z.total (ComplexShape.up ℤ)).X n) := by
  refine DCAG.TotalComplexQuasiIso.isZero_cofan_pt _
    (Z.toGradedObject.isColimitCofanMapObj _ n) (fun i ↦ ?_)
  obtain ⟨⟨p, q⟩, hpq⟩ := i
  exact Functor.map_isZero (HomologicalComplex.eval C (ComplexShape.up ℤ) q) (h p)

/-- A complex all of whose terms vanish has cohomology in every interval. -/
private lemma isGE_and_isLE_of_isZero_X (W : CochainComplex C ℤ) (h : ∀ i, IsZero (W.X i))
    (s t : ℤ) : W.IsGE s ∧ W.IsLE t := by
  constructor
  · rw [CochainComplex.isGE_iff]
    exact fun i _ ↦ HomologicalComplex.ExactAt.of_isZero (h i)
  · rw [CochainComplex.isLE_iff]
    exact fun i _ ↦ HomologicalComplex.ExactAt.of_isZero (h i)

/-- If `b < a`, a bicomplex whose columns vanish outside `[a, b]` has vanishing columns, hence its
total complex has cohomology in every interval. -/
private lemma total_support_of_empty_range
    (Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a b c d : ℤ)
    [Z.HasTotal (ComplexShape.up ℤ)] (hab : b < a)
    (hlo : ∀ p, p < a → IsZero (Z.X p)) (hhi : ∀ p, b < p → IsZero (Z.X p)) :
    CochainComplex.IsGE (Z.total (ComplexShape.up ℤ)) (a + c) ∧
      CochainComplex.IsLE (Z.total (ComplexShape.up ℤ)) (b + d) :=
  isGE_and_isLE_of_isZero_X _ (isZero_total_X_of_zero_columns Z fun p ↦ by
    by_cases hp : p < a
    · exact hlo p hp
    · exact hhi p (by lia)) _ _

/-- The total complex has homology in degrees at most `b + d`. -/
private theorem total_isLE_of_shortExact
    {Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} {a b c d : ℤ}
    [Z.HasTotal (ComplexShape.up ℤ)] (hZa : IsZero (Z.X (a - 1)))
    [(kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).HasTotal (ComplexShape.up ℤ)]
    [(TotalComplexQuasiIso.singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)]
    (hrec : CochainComplex.IsGE ((kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).total
      (ComplexShape.up ℤ)) (a + 1 + c) ∧ CochainComplex.IsLE ((kernel
      (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).total (ComplexShape.up ℤ)) (b + d))
    (hrightLE' : CochainComplex.IsLE ((DCAG.TotalComplexQuasiIso.singleColumn (Z.X a) a).total
      (ComplexShape.up ℤ)) (b + d))
    (hS : (TotalComplexQuasiIso.totalBottomSES Z a hZa).ShortExact) :
    CochainComplex.IsLE (Z.total (ComplexShape.up ℤ)) (b + d) := by
  have : (DCAG.TotalComplexQuasiIso.totalBottomSES Z a hZa).X₁.IsLE (b + d) := hrec.2
  have : (DCAG.TotalComplexQuasiIso.totalBottomSES Z a hZa).X₃.IsLE (b + d) :=
    hrightLE'
  exact middle_isLE_of_shortExact _ hS (b + d)

/-- The total complex of a single column has homology in degrees at most `b + d`. -/
private theorem singleColumn_total_isLE
    {Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} {a b d : ℤ} (hab : ¬b < a)
    [(TotalComplexQuasiIso.singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)]
    (hrightLE : CochainComplex.IsLE ((TotalComplexQuasiIso.singleColumn (Z.X a) a).total
      (ComplexShape.up ℤ)) (a + d)) :
    CochainComplex.IsLE
      ((DCAG.TotalComplexQuasiIso.singleColumn (Z.X a) a).total (ComplexShape.up ℤ)) (b + d) := by
  have := hrightLE
  exact CochainComplex.isLE_of_le
    ((DCAG.TotalComplexQuasiIso.singleColumn (Z.X a) a).total
      (ComplexShape.up ℤ)) (a + d) (b + d) (by lia)

/-- The rows of the double complex have homology between `c` and `d`. -/
private theorem total_rows_isGE_and_isLE {k : ℕ}
    {Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)} {a b c d : ℤ}
    (hk : (b - a + 1).toNat ≤ k + 1) (hlo : ∀ p < a, IsZero (Z.X p))
    (hrow : ∀ (p : ℤ), CochainComplex.IsGE (Z.X p) c ∧ CochainComplex.IsLE (Z.X p) d) (hab : ¬b < a)
    (hZa : IsZero (Z.X (a - 1)))
    (hlo' : ∀ p, p < a + 1 → IsZero ((kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).X p))
    (hhi' : ∀ p, b < p → IsZero ((kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).X p))
    (p : _) :
    CochainComplex.IsGE ((kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).X p) c
      ∧ CochainComplex.IsLE ((kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).X p) d := by
  let Z' : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) := kernel
    (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)
  by_cases hp : p = a
  · subst hp
    have hz : IsZero (Z'.X p) :=
      DCAG.TotalComplexQuasiIso.isZero_kernel_bottomProj_X_self Z p hZa
    have hz' (i : ℤ) : IsZero ((Z'.X p).X i) :=
      Functor.map_isZero (HomologicalComplex.eval C (ComplexShape.up ℤ) i) hz
    exact isGE_and_isLE_of_isZero_X _ hz' c d
  · have hi := DCAG.TotalComplexQuasiIso.isIso_kernel_ι_bottomProj_f Z a hZa p hp
    have := hi
    let e : Z'.X p ≅ Z.X p :=
      asIso ((kernel.ι (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)).f p)
    have : CochainComplex.IsGE (Z.X p) c := (hrow p).1
    have : CochainComplex.IsLE (Z.X p) d := (hrow p).2
    exact ⟨CochainComplex.isGE_of_iso e.symm c, CochainComplex.isLE_of_iso e.symm d⟩

/-- The spectral sequence of a double complex, by induction on the number of columns. If the
columns of `Z` vanish outside `[a, b]` and every column has cohomology in `[c, d]`, then the total
complex of `Z` has cohomology in `[a + c, b + d]`. -/
private lemma total_support_aux (k : ℕ) :
    ∀ (Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a b c d : ℤ),
      (b - a + 1).toNat ≤ k →
      (∀ p, p < a → IsZero (Z.X p)) →
      (∀ p, b < p → IsZero (Z.X p)) →
      (∀ p, CochainComplex.IsGE (Z.X p) c ∧ CochainComplex.IsLE (Z.X p) d) →
      ∀ [Z.HasTotal (ComplexShape.up ℤ)],
        CochainComplex.IsGE (Z.total (ComplexShape.up ℤ)) (a + c) ∧
          CochainComplex.IsLE (Z.total (ComplexShape.up ℤ)) (b + d) := by
  induction k with
  | zero =>
    exact fun Z a b c d hk hlo hhi _ _ ↦
      total_support_of_empty_range Z a b c d (by lia) hlo hhi
  | succ k ih =>
    intro Z a b c d hk hlo hhi hrow _
    by_cases hab : b < a
    · exact total_support_of_empty_range Z a b c d hab hlo hhi
    have hZa : IsZero (Z.X (a - 1)) := hlo _ (by lia)
    let Z' := kernel (DCAG.TotalComplexQuasiIso.bottomProj Z a hZa)
    have hlo' : ∀ p, p < a + 1 → IsZero (Z'.X p) :=
      DCAG.TotalComplexQuasiIso.isZero_bottomTrunc_X a hZa hlo
    have hhi' : ∀ p, b < p → IsZero (Z'.X p) := fun p hp ↦
      DCAG.TotalComplexQuasiIso.isZero_kernel_bottomProj_X Z a hZa p (hhi p hp)
    have hrow' : ∀ p, CochainComplex.IsGE (Z'.X p) c ∧ CochainComplex.IsLE (Z'.X p) d :=
      total_rows_isGE_and_isLE hk hlo hrow hab hZa hlo' hhi'
    have : Z'.HasTotal (ComplexShape.up ℤ) :=
      hasTotal_of_horizontal_bounds Z' (a + 1) b hlo' hhi'
    have := DCAG.TotalComplexQuasiIso.hasTotal_singleColumn (Z.X a) a
    have hrec := ih Z' (a + 1) b c d (by lia) hlo' hhi' hrow'
    obtain ⟨_, _⟩ := hrow a
    have hS := DCAG.TotalComplexQuasiIso.totalBottomSES_shortExact Z a hZa
    refine ⟨?_, total_isLE_of_shortExact hZa hrec
      (singleColumn_total_isLE hab (singleColumn_isLE (Z.X a) a d)) hS⟩
    have := hrec.1
    have : (DCAG.TotalComplexQuasiIso.totalBottomSES Z a hZa).X₁.IsGE (a + c) :=
      CochainComplex.isGE_of_ge (Z'.total (ComplexShape.up ℤ)) (a + c) (a + 1 + c) (by lia)
    have : (DCAG.TotalComplexQuasiIso.totalBottomSES Z a hZa).X₃.IsGE (a + c) :=
      singleColumn_isGE (Z.X a) a c
    exact middle_isGE_of_shortExact _ hS (a + c)

/-- The cohomology of the total complex of a double complex vanishes outside the bounds given by its
rows. -/
private lemma total_support_of_horizontal_bounds
    (Z : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a b c d : ℤ)
    (hlo : ∀ p, p < a → IsZero (Z.X p)) (hhi : ∀ p, b < p → IsZero (Z.X p))
    (hrow : ∀ p, CochainComplex.IsGE (Z.X p) c ∧ CochainComplex.IsLE (Z.X p) d)
    [Z.HasTotal (ComplexShape.up ℤ)] :
    CochainComplex.IsGE (Z.total (ComplexShape.up ℤ)) (a + c) ∧
      CochainComplex.IsLE (Z.total (ComplexShape.up ℤ)) (b + d) :=
  total_support_aux (b - a + 1).toNat Z a b c d le_rfl hlo hhi hrow

/-- A complex all of whose terms vanish is a zero object. -/
private lemma isZero_complex_of_zero_components {D : Type u} [Category* D] [Preadditive D]
    (W : CochainComplex D ℤ) (h : ∀ i, IsZero (W.X i)) : IsZero W := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  exact (h i).eq_of_src _ _

end Bicomplex

/-- A column of the double complex vanishes if the term of the first complex does. -/
private theorem bicomplex_X_isZero {B : Type u} [CommRing B]
    {E : CochainComplex (ModuleCat.{u} B) ℤ} (W : CochainComplex (ModuleCat.{u} B) ℤ) {p : ℤ}
    (hp : IsZero (E.X p)) :
    IsZero
      (((((curriedTensor (ModuleCat.{u} B)).mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj E).obj W).X p) := by
  apply isZero_complex_of_zero_components
  intro q
  change IsZero ((E.X p) ⊗ (W.X q))
  exact Functor.map_isZero ((curriedTensor (ModuleCat.{u} B)).flip.obj (W.X q)) hp

/-- The tensor product of a bounded complex of flats with a cohomologically bounded complex.
If `E` is a complex of flat `B`-modules vanishing outside `[a, b]` and `W` has cohomology in
`[c, d]`, then `E ⊗ W` has cohomology in `[a + c, b + d]`. -/
private lemma flat_tensor_bicomplex_support (B : Type u) [CommRing B]
    (E W : CochainComplex (ModuleCat.{u} B) ℤ) (a b c d : ℤ)
    (hlo : ∀ p, p < a → IsZero (E.X p)) (hhi : ∀ p, b < p → IsZero (E.X p))
    (hflat : ∀ p, Module.Flat B (E.X p)) [W.IsGE c] [W.IsLE d] :
    let Z := (((curriedTensor (ModuleCat.{u} B)).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj E).obj W
    CochainComplex.IsGE (Z.total (ComplexShape.up ℤ)) (a + c) ∧
      CochainComplex.IsLE (Z.total (ComplexShape.up ℤ)) (b + d) := by
  dsimp only
  let Z := (((curriedTensor (ModuleCat.{u} B)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj E).obj W
  have hzero (p : ℤ) (hp : IsZero (E.X p)) : IsZero (Z.X p) := bicomplex_X_isZero W hp
  have hrow (p : ℤ) : CochainComplex.IsGE (Z.X p) c ∧ CochainComplex.IsLE (Z.X p) d := by
    have : Module.Flat B (E.X p) := hflat p
    let F := tensorLeft (E.X p)
    have hF : F.PreservesHomology := Functor.preservesHomologyOfExact F
    constructor
    · change CochainComplex.IsGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) c
      rw [CochainComplex.isGE_iff]
      intro i hi
      rw [HomologicalComplex.exactAt_iff]
      exact (W.exactAt_of_isGE c i hi).map F
    · change CochainComplex.IsLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj W) d
      rw [CochainComplex.isLE_iff]
      intro i hi
      rw [HomologicalComplex.exactAt_iff]
      exact (W.exactAt_of_isLE d i hi).map F
  have : Z.HasTotal (ComplexShape.up ℤ) :=
    hasTotal_of_horizontal_bounds Z a b (fun p hp ↦ hzero p (hlo p hp))
      (fun p hp ↦ hzero p (hhi p hp))
  exact total_support_of_horizontal_bounds Z a b c d (fun p hp ↦ hzero p (hlo p hp))
    (fun p hp ↦ hzero p (hhi p hp)) hrow

/-! ### The projection formula, in the form used here -/

section Projection

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- An exact functor commutes with cohomology: if `Y` is the image of the complex `X` under `G`,
then `H^i(Y)` is the image of `H^i(X)`. -/
private noncomputable def mapHomologyIsoOfIso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (G : C ⥤ D) [G.Additive] [G.PreservesHomology] (X : CochainComplex C ℤ)
    (Y : CochainComplex D ℤ) (e : (G.mapHomologicalComplex (.up ℤ)).obj X ≅ Y) (i : ℤ) :
    G.obj (X.homology i) ≅ Y.homology i :=
  (ShortComplex.mapHomologyIso (X.sc i) G).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ i).mapIso e

/-- The projection formula on cohomology. For a complex `K` of `B`-modules and a complex `P` of
`A`-modules, the degree-`i` cohomology of `K ⊗_B (B ⊗_A P)`, restricted to `A`, is the degree-`i`
cohomology of `(restrict K) ⊗_A P`. -/
private noncomputable def restrictTensorExtendHomologyIso
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (P : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    (ModuleCat.restrictScalars (algebraMap A B)).obj
        (((tensorLeft K).obj
          ((CochainComplex.extendScalars (algebraMap A B)).obj P)).homology i) ≅
      ((tensorLeft ((CochainComplex.restrictScalars (algebraMap A B)).obj K)).obj P).homology i :=
  mapHomologyIsoOfIso (ModuleCat.restrictScalars (algebraMap A B)) _ _
    (DCAG.TorAmplitude.FaithfullyFlat.restrictTensorLeftExtendIso A B K P) i

/-- Tor amplitudes add under tensor product, at the level of ordinary complexes. Let `E` be a
complex of flat `B`-modules vanishing outside `[a, b]` and let `F` be a complex of `B`-modules whose
restriction to `A` satisfies the resolution-computed Tor-amplitude condition for `[c, d]`. Then the
restriction of `E ⊗ F` to `A` satisfies it for `[a + c, b + d]`. -/
private lemma resolved_tensor_restricted (E F : CochainComplex (ModuleCat.{u} B) ℤ) (a b c d : ℤ)
    (hElo : ∀ p, p < a → IsZero (E.X p)) (hEhi : ∀ p, b < p → IsZero (E.X p))
    (hflat : ∀ p, Module.Flat B (E.X p))
    (hF : HasResolvedTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A B)).obj F) c d) :
    HasResolvedTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A B)).obj (E ⊗ F)) (a + c) (b + d) := by
  intro M P m π hPLE hPproj hπ i hi
  set V := (CochainComplex.extendScalars (algebraMap A B)).obj P with hV
  set W := (tensorLeft F).obj V with hW
  have hWz : ∀ j : ℤ, (j < c ∨ d < j) → IsZero (W.homology j) := by
    intro j hj
    rw [← DCAG.TorAmplitude.FaithfullyFlat.isZero_restrictScalars_iff
      (algebraMap A B) (W.homology j)]
    exact (hF M P m π hPLE hPproj hπ j hj).of_iso (restrictTensorExtendHomologyIso A B F P j)
  have : W.IsGE c := (CochainComplex.isGE_iff _ _).mpr fun j hj ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hWz j (Or.inl hj))
  have : W.IsLE d := (CochainComplex.isLE_iff _ _).mpr fun j hj ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hWz j (Or.inr hj))
  have hEW := flat_tensor_bicomplex_support B E W a b c d hElo hEhi hflat
  have hz : IsZero ((E ⊗ W).homology i) := by
    rcases hi with hi | hi
    · have : CochainComplex.IsGE (E ⊗ W) (a + c) := hEW.1
      exact (E ⊗ W).isZero_of_isGE (a + c) i hi
    · have : CochainComplex.IsLE (E ⊗ W) (b + d) := hEW.2
      exact (E ⊗ W).isZero_of_isLE (b + d) i hi
  have hz' : IsZero (((E ⊗ F) ⊗ V).homology i) :=
    hz.of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso (α_ E F V))
  exact (Functor.map_isZero (ModuleCat.restrictScalars (algebraMap A B)) hz').of_iso
    (restrictTensorExtendHomologyIso A B (E ⊗ F) P i).symm

end Projection

/-! ### Tor amplitude of a derived tensor product -/

section Main

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Let `A → B` be a map of commutative rings and let `K` and `L` be complexes of `B`-modules. If
`K` has Tor amplitude in `[a, b]` as a complex of `B`-modules, and `L` has Tor amplitude in `[c, d]`
as a complex of `A`-modules, then `K ⊗_B^L L` has Tor amplitude in `[a + c, b + d]` as a complex of
`A`-modules ([Stacks, Tag 0B66]). -/
theorem hasTorAmplitudeIn_derivedTensor
    (TA : CochainComplex.DerivedTensor.DerivedTensorProduct A)
    (TB : CochainComplex.DerivedTensor.DerivedTensorProduct B)
    (comparisonB : ∀ N : ModuleCat.{u} B,
      DerivedCategory.Q ⋙ TB.tensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedB : ∀ N : ModuleCat.{u} B,
      (TB.tensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj N)).IsLeftDerivedFunctor
          (comparisonB N)
          (HomologicalComplex.quasiIso (ModuleCat.{u} B) (ComplexShape.up ℤ)))
    (K L : CochainComplex (ModuleCat.{u} B) ℤ) (a b c d : ℤ)
    (hK : DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn (derivedTensoringOfCertified TB)
      (DerivedCategory.Q.obj K) a b)
    (hL : DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn (derivedTensoringOfCertified TA)
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj L)) c d) :
    DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn (derivedTensoringOfCertified TA)
      ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj
        ((TB.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L)))
      (a + c) (b + d) := by
  obtain ⟨E, hEflat, hEGE, hELE, ⟨eK⟩⟩ :=
    (hasTorAmplitude_iff_hasFlatRepresentative comparisonB isLeftDerivedB
        (DerivedCategory.Q.obj K) a b).mp
      ((hasTorAmplitudeIn_iff_hasTorAmplitude TB comparisonB isLeftDerivedB _ a b).mp hK)
  have := hEGE
  have := hELE
  have (n : ℤ) : Module.Flat B (E.X n) := hEflat n
  have hEKF : E.KFlat := CochainComplex.KFlat.kFlat_of_flat E b
  obtain ⟨F, q, hFKF, -, _, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} L
  let eF : DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj L := asIso (DerivedCategory.Q.map q)
  let RD := (ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory
  have hFres : HasResolvedTorAmplitude
      ((CochainComplex.restrictScalars (algebraMap A B)).obj F) c d :=
    (hasTorAmplitudeIn_iff_resolved TA _ c d).mp
      (hasTorAmplitudeIn_of_iso _
        ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategoryFactors.app F)
        (hasTorAmplitudeIn_of_iso _ (RD.mapIso eF.symm) hL))
  have hOrd' : DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn (derivedTensoringOfCertified TA)
      (DerivedCategory.Q.obj ((CochainComplex.restrictScalars (algebraMap A B)).obj (E ⊗ F)))
      (a + c) (b + d) :=
    (hasTorAmplitudeIn_iff_resolved TA _ (a + c) (b + d)).mpr
      (resolved_tensor_restricted A B E F a b c d (fun p hp ↦ E.isZero_of_isStrictlyGE a p hp)
        (fun p hp ↦ E.isZero_of_isStrictlyLE b p hp) hEflat hFres)
  let eTensor : (TB.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (E ⊗ F) :=
    (TB.tensor.mapIso eK).app (DerivedCategory.Q.obj L) ≪≫
      (TB.tensor.obj (DerivedCategory.Q.obj E)).mapIso eF.symm ≪≫ TB.comparison E F hEKF hFKF
  exact hasTorAmplitudeIn_of_iso _
    (((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategoryFactors.app
      (E ⊗ F)).symm ≪≫ RD.mapIso eTensor.symm) hOrd'

end Main

end

end DCAG.TorAmplitude
