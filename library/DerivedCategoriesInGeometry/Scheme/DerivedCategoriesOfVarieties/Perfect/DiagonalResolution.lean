/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DiagonalResolution.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Resolutions of the diagonal

Let `X` be separated and of finite type over a Noetherian ring `R`. If every coherent module on
`X ×_R X` is a quotient of an external tensor product `ℰ ⊠ 𝒢` of finite locally free modules
[Stacks, Tag 0FZ0], then `𝒪_Δ = Δ_*𝒪_X` has a resolution by such products [Stacks, Tag 0FZ2].

## Main definitions

* `AlgebraicGeometry.ExternalTensorCover`: a surjection `ℰ ⊠ 𝒢 ⟶ M` with `ℰ` and `𝒢` finite locally
  free.
* `AlgebraicGeometry.DiagonalResolution`: an exact complex `… → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0`.
* `AlgebraicGeometry.DiagonalResolution.originalComplex`,
  `AlgebraicGeometry.DiagonalResolution.augmentation`: the complex `… → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀` and its
  map to `𝒪_Δ`.

## Main results

* `AlgebraicGeometry.nonempty_diagonalResolution_of_externalTensorCovers`: a resolution exists if
  every coherent module is such a quotient.

## References

* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
* [Stacks Project, Tag 0FZ2](https://stacks.math.columbia.edu/tag/0FZ2)
* [Stacks Project, Tag 0G09](https://stacks.math.columbia.edu/tag/0G09)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- A surjection onto a module on `X ×_R X` from the external tensor product of two finite locally
free modules on `X` [Stacks, Tag 0FZ0]. -/
structure ExternalTensorCover (f : X ⟶ Spec (.of R)) (M : (pullback f f).Modules) where
  /-- The first factor of the covering external tensor product. -/
  left : X.Modules
  /-- The second factor of the covering external tensor product. -/
  right : X.Modules
  /-- The first factor is finite locally free. -/
  left_finiteLocallyFree :
    SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) left
  /-- The second factor is finite locally free. -/
  right_finiteLocallyFree :
    SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) right
  /-- The covering map. -/
  map : externalTensorProduct f f left right ⟶ M
  /-- The covering map is surjective. -/
  epi : Epi map

/-- A scheme locally of finite type over a Noetherian ring is locally Noetherian. -/
@[stacks 01T6 "locally Noetherian case: `f` locally of finite type, `S` locally Noetherian"]
private theorem isLocallyNoetherian_of_locallyOfFiniteType [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] : IsLocallyNoetherian X :=
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  LocallyOfFiniteType.isLocallyNoetherian f

/-- The external tensor product of two finite locally free modules is coherent. -/
theorem isCoherent_externalTensorProduct [IsNoetherianRing R] (f : X ⟶ Spec (.of R))
    [LocallyOfFiniteType f] (E G : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) E)
    (hG : SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) G) :
    (externalTensorProduct f f E G).IsCoherent := by
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have key : ∀ (g : pullback f f ⟶ X) (F : X.Modules),
      SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) F →
        ((Scheme.Modules.pullback g).obj F).IsCoherent := fun g F hF ↦ by
    have := hF
    have := DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X F
    exact isCoherent_pullback g F
  have hEp := key (pullback.fst f f) E hE
  have hGp := key (pullback.snd f f) G hG
  exact @AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent (pullback f f).toRingedSpace
    ((Scheme.Modules.pullback (pullback.fst f f)).obj E)
    ((Scheme.Modules.pullback (pullback.snd f f)).obj G) hEp hGp

/-- The structure sheaf of the diagonal is coherent. -/
theorem isCoherent_diagonalUnit [IsNoetherianRing R] (f : X ⟶ Spec (.of R))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    ((Scheme.Modules.pushforward (pullback.diagonal f)).obj
      (SheafOfModules.unit X.ringCatSheaf)).IsCoherent := by
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have : IsLocallyNoetherian (pullback f f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f f)
  have hUnit : (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X
  have hUnitQC : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent ∧
      (SheafOfModules.unit X.ringCatSheaf).IsFiniteType :=
    ((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X
      (SheafOfModules.unit X.ringCatSheaf)).out 1 2).mp hUnit
  have : (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent := hUnitQC.1
  have : (SheafOfModules.unit X.ringCatSheaf).IsCoherent := hUnit
  have : IsFinite (pullback.diagonal f) := inferInstance
  exact DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite
    (pullback.diagonal f) (SheafOfModules.unit X.ringCatSheaf)

/-- A map to the kernel of `q`, followed by the inclusion and `q`, is zero. -/
private lemma kernel_comp_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C] [HasKernels C]
    {A B T : C} (q : A ⟶ B) (g : T ⟶ kernel q) : (g ≫ kernel.ι q) ≫ q = 0 := by
  rw [Category.assoc, kernel.condition, comp_zero]

/-- A map to the kernel of `q`, followed by the inclusion and by `q ≫ h`, is zero. -/
private lemma kernel_comp_comp_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasKernels C] {A B D T : C} (q : A ⟶ B) (g : T ⟶ kernel q) (h : B ⟶ D) :
    (g ≫ kernel.ι q) ≫ (q ≫ h) = 0 := by
  rw [← Category.assoc, kernel_comp_eq_zero, zero_comp]

/-- A resolution of the structure sheaf of the diagonal of `X` over `R` by external tensor products
of finite locally free modules, as an exact complex with `𝒪_Δ` in degree zero. -/
structure DiagonalResolution (f : X ⟶ Spec (.of R)) where
  /-- The chain complex underlying the augmented resolution. -/
  complex : ChainComplex (pullback f f).Modules ℕ
  /-- The complex is exact in every degree. -/
  acyclic : complex.Acyclic
  /-- The first factors in the external tensor products. -/
  left : ℕ → X.Modules
  /-- The second factors in the external tensor products. -/
  right : ℕ → X.Modules
  /-- Every first factor is finite locally free. -/
  left_finiteLocallyFree (i : ℕ) :
    SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) (left i)
  /-- Every second factor is finite locally free. -/
  right_finiteLocallyFree (i : ℕ) :
    SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) (right i)
  /-- The degree-zero term is the direct image of the structure sheaf along the diagonal. -/
  zeroIso : complex.X 0 ≅
    (Scheme.Modules.pushforward (pullback.diagonal f)).obj (SheafOfModules.unit _)
  /-- The term in degree `i + 1` is the external tensor product of the corresponding finite
  locally free modules. -/
  termIso (i : ℕ) :
    complex.X (i + 1) ≅ externalTensorProduct f f (left i) (right i)

namespace DiagonalResolution

section OriginalComplex

variable {f : X ⟶ Spec (.of R)} (r : DiagonalResolution f)

/-- The complex `… → ℰ₂ ⊠ 𝒢₂ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀` of a resolution of the diagonal, without `𝒪_Δ`
[Stacks, Tag 0G09]. -/
@[stacks 0G09]
def originalComplex : ChainComplex (pullback f f).Modules ℕ where
  X i := r.complex.X (i + 1)
  d i j := r.complex.d (i + 1) (j + 1)
  shape i j h := r.complex.shape _ _ (by
    simp only [ComplexShape.down_Rel] at h ⊢
    lia)
  d_comp_d' _ _ _ _ _ := r.complex.d_comp_d _ _ _

/-- The term of degree `i` of `originalComplex` is that of degree `i + 1` of the resolution. -/
@[simp]
theorem originalComplex_X (i : ℕ) : r.originalComplex.X i = r.complex.X (i + 1) := rfl

/-- The differentials of `originalComplex` are those of the resolution, one degree higher. -/
@[simp]
theorem originalComplex_d (i j : ℕ) :
    r.originalComplex.d i j = r.complex.d (i + 1) (j + 1) := rfl

/-- The map `ℰ₀ ⊠ 𝒢₀ ⟶ 𝒪_Δ` of a resolution of the diagonal. -/
def augmentation : r.originalComplex.X 0 ⟶
    (Scheme.Modules.pushforward (pullback.diagonal f)).obj (SheafOfModules.unit _) :=
  r.complex.d 1 0 ≫ r.zeroIso.hom

/-- The map `ℰ₀ ⊠ 𝒢₀ ⟶ 𝒪_Δ` is an epimorphism. -/
theorem epi_augmentation : Epi r.augmentation := by
  have hexact : (ShortComplex.mk (r.complex.d 1 0) (r.complex.d 0 0)
      (r.complex.d_comp_d 1 0 0)).Exact :=
    (r.complex.exactAt_iff' 1 0 0 (by simp) (by simp)).1 (r.acyclic 0)
  have hepi : Epi (r.complex.d 1 0) := (ShortComplex.exact_iff_epi _ (by simp)).1 hexact
  exact epi_comp' hepi inferInstance

end OriginalComplex

variable [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f]
  (cover : ∀ M : (pullback f f).Modules, M.IsCoherent → ExternalTensorCover f M)
  (M₀ : (pullback f f).Modules) (hM₀ : M₀.IsCoherent)

/-- The modules that are covered one after the other: `M₀`, then the kernel of each cover. -/
def state : ℕ → {M : (pullback f f).Modules // M.IsCoherent}
  | 0 => ⟨M₀, hM₀⟩
  | n + 1 =>
      let C := cover (state n).1 (state n).2
      haveI : (externalTensorProduct f f C.left C.right).IsCoherent :=
        isCoherent_externalTensorProduct f C.left C.right
          C.left_finiteLocallyFree C.right_finiteLocallyFree
      haveI : (state n).1.IsCoherent := (state n).2
      ⟨kernel C.map, DCAG.SheafOfModules.isCoherent_kernel C.map⟩

/-- The cover chosen for the `n`-th of these modules. -/
def coverAt (n : ℕ) : ExternalTensorCover f (state f cover M₀ hM₀ n).1 :=
  cover (state f cover M₀ hM₀ n).1 (state f cover M₀ hM₀ n).2

/-- The term of degree `n` of the resolution of `M₀`. -/
def obj : ℕ → (pullback f f).Modules
  | 0 => M₀
  | n + 1 =>
      externalTensorProduct f f (coverAt f cover M₀ hM₀ n).left (coverAt f cover M₀ hM₀ n).right

/-- The differential from degree `n + 1` to degree `n`. -/
def differential (n : ℕ) :
    obj f cover M₀ hM₀ (n + 1) ⟶ obj f cover M₀ hM₀ n :=
  match n with
  | 0 => (coverAt f cover M₀ hM₀ 0).map
  | n + 1 =>
      (coverAt f cover M₀ hM₀ (n + 1)).map ≫ kernel.ι (coverAt f cover M₀ hM₀ n).map

/-- The differential from degree one is the first cover. -/
theorem differential_zero :
    differential f cover M₀ hM₀ 0 = (coverAt f cover M₀ hM₀ 0).map := rfl

/-- The differential from degree `n + 2` is the cover of the kernel of the previous cover, followed
by the inclusion of this kernel. -/
theorem differential_succ (n : ℕ) :
    differential f cover M₀ hM₀ (n + 1) =
      (coverAt f cover M₀ hM₀ (n + 1)).map ≫ kernel.ι (coverAt f cover M₀ hM₀ n).map := rfl

/-- Two consecutive differentials compose to zero. -/
theorem differential_comp (n : ℕ) :
    differential f cover M₀ hM₀ (n + 1) ≫ differential f cover M₀ hM₀ n = 0 := by
  cases n with
  | zero =>
      rw [differential_succ, differential_zero]
      exact kernel_comp_eq_zero _ _
  | succ n =>
      rw [differential_succ, differential_succ]
      exact kernel_comp_comp_eq_zero _ _ _

/-- The resolution of `M₀` as a chain complex. -/
def complexOf : ChainComplex (pullback f f).Modules ℕ :=
  ChainComplex.of (obj f cover M₀ hM₀) (differential f cover M₀ hM₀)
    (differential_comp f cover M₀ hM₀)

/-- If `m : B ⟶ D` is a monomorphism and `e : T ⟶ ker q` an epimorphism, then `T ⟶ A ⟶ D`, the maps
being `e` followed by the inclusion and `q ≫ m`, is exact at `A`. -/
theorem shortComplex_exact_of_epi_to_kernel {C : Type*} [Category C] [Abelian C]
    {A B D T : C} (q : A ⟶ B) (m : B ⟶ D) (hm : Mono m) (e : T ⟶ kernel q) (he : Epi e) :
    (ShortComplex.mk (e ≫ kernel.ι q) (q ≫ m) (by simp)).Exact := by
  have := hm
  have := he
  refine (ShortComplex.exact_iff_epi_kernel_lift _).2 ?_
  have heq : kernel.lift (q ≫ m) (e ≫ kernel.ι q) (by simp) = e ≫ (kernelCompMono q m).inv := by
    apply (cancel_mono (kernel.ι (q ≫ m))).mp
    simp [Category.assoc]
  rw [heq]
  infer_instance

/-- Two consecutive differentials are exact. -/
theorem exact_differential (n : ℕ) :
    (ShortComplex.mk (differential f cover M₀ hM₀ (n + 1)) (differential f cover M₀ hM₀ n)
      (differential_comp f cover M₀ hM₀ n)).Exact := by
  have h (n : ℕ) := (coverAt f cover M₀ hM₀ n).epi
  cases n with
  | zero =>
    have := shortComplex_exact_of_epi_to_kernel (coverAt f cover M₀ hM₀ 0).map
      (𝟙 (state f cover M₀ hM₀ 0).1) inferInstance (coverAt f cover M₀ hM₀ 1).map (h 1)
    simp only [Category.comp_id] at this
    exact this
  | succ n =>
    exact shortComplex_exact_of_epi_to_kernel (coverAt f cover M₀ hM₀ (n + 1)).map
      (kernel.ι (coverAt f cover M₀ hM₀ n).map) equalizer.ι_mono
      (coverAt f cover M₀ hM₀ (n + 2)).map (h (n + 2))

/-- The resolution of `M₀` is exact in every degree. -/
theorem complexOf_acyclic : (complexOf f cover M₀ hM₀).Acyclic := by
  intro n
  cases n with
  | zero =>
      refine ((complexOf f cover M₀ hM₀).exactAt_iff' (i := 1) (j := 0) 0
        (by simp) (by simp)).2 ?_
      refine (ShortComplex.exact_iff_epi (ShortComplex.mk
        (differential f cover M₀ hM₀ 0) 0 (by simp)) (by simp)).2 ?_
      exact (coverAt f cover M₀ hM₀ 0).epi
  | succ n =>
      refine ((complexOf f cover M₀ hM₀).exactAt_iff' (i := n + 1 + 1) (j := n + 1) n
        (by simp) (by simp)).2 ?_
      simp only [complexOf, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
        ChainComplex.of_X, ChainComplex.of_d]
      exact exact_differential f cover M₀ hM₀ n

/-- A resolution of the diagonal, from a cover of each coherent module on `X ×_R X` by an external
tensor product. -/
def ofExternalTensorCovers [QuasiCompact f] [IsSeparated f] : DiagonalResolution f :=
  let M₀ : (pullback f f).Modules :=
    (Scheme.Modules.pushforward (pullback.diagonal f)).obj (SheafOfModules.unit _)
  let hM₀ : M₀.IsCoherent := isCoherent_diagonalUnit f
  { complex := complexOf f cover M₀ hM₀
    acyclic := complexOf_acyclic f cover M₀ hM₀
    left := fun i ↦ (coverAt f cover M₀ hM₀ i).left
    right := fun i ↦ (coverAt f cover M₀ hM₀ i).right
    left_finiteLocallyFree := fun i ↦ (coverAt f cover M₀ hM₀ i).left_finiteLocallyFree
    right_finiteLocallyFree := fun i ↦ (coverAt f cover M₀ hM₀ i).right_finiteLocallyFree
    zeroIso := Iso.refl _
    termIso := fun _ ↦ Iso.refl _ }

end DiagonalResolution

/-- If every coherent module on `X ×_R X` is a quotient of an external tensor product of finite
locally free modules, the diagonal has a resolution by such products [Stacks, Tag 0FZ2]. -/
theorem nonempty_diagonalResolution_of_externalTensorCovers [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (cover : ∀ M : (pullback f f).Modules, M.IsCoherent → ExternalTensorCover f M) :
    Nonempty (DiagonalResolution f) :=
  ⟨DiagonalResolution.ofExternalTensorCovers f cover⟩

end AlgebraicGeometry
