/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/LocallyFree/SheafBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locally free modules and locally free sheaves on an affine scheme

Let `M` be a module over a commutative ring `R`. The quasi-coherent sheaf `M^~` on `Spec R` is
finite locally free if and only if `M` is, and likewise in rank `r`.

## Main definitions

* `Module.IsFiniteLocallyFree`, `Module.IsFiniteLocallyFreeOfRank`: finite locally free modules.
* `AlgebraicGeometry.Scheme.Modules.IsLocallyFree`, `….IsFiniteLocallyFree`,
  `….IsFiniteLocallyFreeOfRank`: locally free sheaves of modules on a scheme.
* `tildeRestrictBasicOpenIso`: the restriction of `M^~` to `D(f) ≅ Spec R_f` is `(M_f)^~`.

## Main results

* `Module.isFiniteLocallyFree_iff_finite_projective`: finite locally free modules are the finite
  projective ones.
* `isFiniteLocallyFree_tilde_iff`, `isFiniteLocallyFreeOfRank_tilde_iff`: `M^~` is finite locally
  free (of rank `r`) if and only if `M` is.

## References

* [Stacks Project, Tag 00NW](https://stacks.math.columbia.edu/tag/00NW)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05JM](https://stacks.math.columbia.edu/tag/05JM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v

/-! ### Finite locally free modules -/

/-- An `R`-module `M` is *finite locally free* if `Spec R` is covered by opens `D(f i)` such that
`M_{f i}` is a finite free `R_{f i}`-module. -/
@[stacks 00NW "(2)",
  ega "0 5.4.1" "affine case",
  ega "II 6.5.1" "(I), special case",
  ega "III 7.9.1",
  ega "IV 18.2.7" "partial",
  ega "IV 21.5.3" "special case",
  sga "1 VIII 7.6" "affine module condition",
  sga "6 IV 2.1" "special case",
  stacks 027R "finite locally free modules"]
def Module.IsFiniteLocallyFree (R : Type u) [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] : Prop :=
  ∃ (ι : Type u) (f : ι → R), Ideal.span (Set.range f) = ⊤ ∧
    ∀ i, Module.Free (Localization.Away (f i))
        (LocalizedModule (Submonoid.powers (f i)) M) ∧
      Module.Finite (Localization.Away (f i))
        (LocalizedModule (Submonoid.powers (f i)) M)

/-- A module is finite locally free if and only if it is finite and projective. -/
theorem Module.isFiniteLocallyFree_iff_finite_projective (R : Type u) [CommRing R]
    (M : Type u) [AddCommGroup M] [Module R M] :
    Module.IsFiniteLocallyFree R M ↔ Module.Finite R M ∧ Module.Projective R M := by
  refine Iff.trans ⟨?_, ?_⟩ ((Module.finite_projective_tfae R M).out 7 2)
  · rintro ⟨ι, f, hf, h⟩
    exact ⟨Set.range f, hf, by rintro _ ⟨i, rfl⟩; exact h i⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, Subtype.val, by simpa using hs, fun f ↦ h f f.2⟩

/-- An `R`-module `M` is *finite locally free of rank `r`* if `Spec R` is covered by opens `D(f i)`
such that `M_{f i}` has a basis of `r` elements over `R_{f i}`. -/
@[stacks 00NW "(3)",
  ega "0 5.4.1" "affine case, rank n",
  ega "II 6.5.1" "(I), special case",
  ega "IV 18.2.7" "partial", sga "4½ Arcata 1.4.2", sga "6 X 6.1" "partial"]
def Module.IsFiniteLocallyFreeOfRank (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (r : ℕ) : Prop :=
  ∃ (ι : Type u) (f : ι → R), Ideal.span (Set.range f) = ⊤ ∧
    ∀ i, Nonempty (Basis (Fin r) (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i)) M))

/-! ### Locally free sheaves -/

/-- A sheaf of modules `F` on `X` is *locally free* if every point of `X` has an open neighbourhood
`U` such that `F|_U` is a direct sum of copies of `𝒪_U`. -/
@[ega "0 5.4.1", ega "III 7.9.1", ega "IV 2.1.12", ega "IV 21.5.3" "partial", sga "1 II 5.7"]
def AlgebraicGeometry.Scheme.Modules.IsLocallyFree {X : Scheme.{u}}
    (F : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (I : Type u),
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} I)

/-- A sheaf of modules `F` on `X` is *finite locally free* if every point of `X` has an open
neighbourhood `U` such that `F|_U` is a finite direct sum of copies of `𝒪_U`. -/
@[ega "0 5.4.1",
  ega "III 4.6.2",
  ega "III 7.9.1",
  ega "IV 21.13.3",
  ega "IV 21.5.3" "partial",
  sga "1 VIII 7.6" "partial",
  sga "3 V 4.2",
  sga "3 VIB 13.5",
  sga "6 II 2.2.1" "objects of Loclib(U)",
  sga "6 IV 2.1" "special case",
  sga "6 VIII 2.4"]
def AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree {X : Scheme.{u}}
    (F : X.Modules) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (I : Type u) (_ : Finite I),
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} I)

/-- A sheaf of modules `F` on `X` is *finite locally free of rank `r`* if every point of `X` has an
open neighbourhood `U` such that `F|_U` is a direct sum of `r` copies of `𝒪_U`. -/
@[ega "0 5.4.1",
  ega "II 6.5.1" "(I), special case",
  ega "IV 21.13.3",
  sga "3 I 4.6.3.1" "partial",
  sga "3 V 4.2",
  sga "3 VIB 13.5",
  sga "6 X 6.1" "partial"]
def AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank {X : Scheme.{u}}
    (F : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U),
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} (ULift (Fin r)))

namespace AlgebraicGeometry

/-- The restriction of a free sheaf of modules along an open immersion is free on the same set. -/
@[sga "4 IV 13.4" "special case"]
noncomputable def Scheme.Modules.restrictFunctorObjFreeIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (I : Type u) :
    (Scheme.Modules.restrictFunctor g).obj (SheafOfModules.free.{u} I) ≅
      SheafOfModules.free.{u} I :=
  have : (Opens.map g.base).IsRightAdjoint := ⟨_, ⟨g.isOpenEmbedding.isOpenMap.adjunction⟩⟩
  have : (Opens.map g.base).Final := Functor.final_of_isRightAdjoint _
  have : (SheafOfModules.pushforward.{u} g.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isRightAdjoint
  (Scheme.Modules.restrictFunctorIsoPullback g).app _ ≪≫
    SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I

/-! ### The sheaf associated to a module on a standard open -/

section Tilde

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- The sheaf `M^~` is free on `J` if and only if `M` has a basis indexed by `J`. -/
theorem nonempty_tilde_iso_free_iff_basis (J : Type u) :
    Nonempty (tilde (R := CommRingCat.of R) (ModuleCat.of R M) ≅ SheafOfModules.free.{u} J) ↔
      Nonempty (Module.Basis J R M) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨⟨(tilde.fullyFaithfulFunctor (R := CommRingCat.of R).preimageIso
    (Y := ModuleCat.of R (J →₀ R)) (e ≪≫ (tildeFinsupp J).symm)).toLinearEquiv⟩⟩, fun ⟨b⟩ ↦ ⟨?_⟩⟩
  exact (tilde.functor (CommRingCat.of R)).mapIso b.repr.toModuleIso ≪≫ tildeFinsupp J

/-- The sheaf `M^~` is free if and only if `M` is. -/
theorem exists_tilde_iso_free_iff :
    (∃ I : Type u, Nonempty
      (tilde (R := CommRingCat.of R) (ModuleCat.of R M) ≅ SheafOfModules.free.{u} I)) ↔
        Module.Free R M := by
  rw [Module.free_def]
  exact exists_congr (nonempty_tilde_iso_free_iff_basis R M)

/-- The standard open `D(f)` of the scheme `Spec R`. -/
@[sga "4 XIV 4.3"]
noncomputable def specBasicOpen (f : R) : (Spec (CommRingCat.of R)).Opens :=
  PrimeSpectrum.basicOpen f

/-- Extension of scalars along the structure map of an algebra `S` is the tensor product with
`S`. -/
noncomputable def _root_.ModuleCat.extendScalarsAlgebraMapIso (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≅ ModuleCat.of S (TensorProduct R S M) :=
  let S' := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  have : IsScalarTower R S S' := .of_algebraMap_smul fun _ _ ↦ rfl
  let e : S' ≃ₗ[S] S := .refl S S
  (TensorProduct.AlgebraTensorModule.congr e (.refl R M)).toModuleIso

/-- Sheaves of modules on `D(f)` are sheaves of modules on `Spec R_f`. -/
noncomputable def specBasicOpenModulesEquiv (f : R) :
    (specBasicOpen R f).toScheme.Modules ≌
      (Spec (CommRingCat.of (Localization.Away f))).Modules :=
  letI e : (specBasicOpen R f).toScheme ≅ _ := basicOpenIsoSpecAway (R := CommRingCat.of R) f
  .mk (Scheme.Modules.restrictFunctor e.inv) (Scheme.Modules.restrictFunctor e.hom)
    (Scheme.Modules.restrictFunctorId.symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id.symm ≪≫
        Scheme.Modules.restrictFunctorComp e.hom e.inv)
    ((Scheme.Modules.restrictFunctorComp e.inv e.hom).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id ≪≫ Scheme.Modules.restrictFunctorId)

/-- The restriction of `M^~` to `D(f) ≅ Spec R_f` is `(M_f)^~`. -/
noncomputable def tildeRestrictBasicOpenIso (f : R) :
    (specBasicOpenModulesEquiv R f).functor.obj
        ((tilde (R := CommRingCat.of R) (ModuleCat.of R M)).restrict (specBasicOpen R f).ι) ≅
      tilde (R := CommRingCat.of (Localization.Away f))
        (ModuleCat.of (Localization.Away f) (LocalizedModule (Submonoid.powers f) M)) :=
  letI φ : CommRingCat.of R ⟶ CommRingCat.of (Localization.Away f) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away f))
  letI e : (specBasicOpen R f).toScheme ≅ _ := basicOpenIsoSpecAway (R := CommRingCat.of R) f
  haveI he : e.inv ≫ (specBasicOpen R f).ι = Spec.map φ := by
    simp [e, φ, basicOpenIsoSpecAway, specBasicOpen]
  haveI : IsOpenImmersion (Spec.map φ) := he ▸ inferInstance
  (Scheme.Modules.restrictFunctorComp e.inv (specBasicOpen R f).ι).symm.app _ ≪≫
    (Scheme.Modules.restrictFunctorCongr he).app _ ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map φ)).app _ ≪≫
    (DCAG.AlgebraicGeometry.SectionsColimit.tildePullbackIso φ).app _ ≪≫
    (tilde.functor _).mapIso (ModuleCat.extendScalarsAlgebraMapIso R (Localization.Away f) _ ≪≫
      (LocalizedModule.isBaseChange (Submonoid.powers f) M).equiv.toModuleIso)

/-- The restriction of `M^~` to `D(f)` is free on `J` if and only if `M_f` has a basis indexed by
`J`. -/
theorem nonempty_tilde_restrict_basicOpen_iso_free_iff_basis (f : R) (J : Type u) :
    Nonempty ((tilde (R := CommRingCat.of R) (ModuleCat.of R M)).restrict (specBasicOpen R f).ι ≅
        SheafOfModules.free.{u} J) ↔
      Nonempty (Module.Basis J (Localization.Away f)
        (LocalizedModule (Submonoid.powers f) M)) := by
  rw [← nonempty_tilde_iso_free_iff_basis]
  let F := (specBasicOpenModulesEquiv R f).functor
  let e : F.obj (SheafOfModules.free.{u} J) ≅ SheafOfModules.free.{u} J :=
    Scheme.Modules.restrictFunctorObjFreeIso
      (basicOpenIsoSpecAway (R := CommRingCat.of R) f).inv J
  exact ⟨fun ⟨i⟩ ↦ ⟨(tildeRestrictBasicOpenIso R M f).symm ≪≫ F.mapIso i ≪≫ e⟩,
    fun ⟨i⟩ ↦ ⟨F.preimageIso (tildeRestrictBasicOpenIso R M f ≪≫ i ≪≫ e.symm)⟩⟩

/-- The restriction of `M^~` to `D(f)` is free of rank `r` if and only if `M_f` has a basis of `r`
elements. -/
theorem nonempty_tilde_restrict_basicOpen_iso_free_fin_iff_basis (f : R) (r : ℕ) :
    Nonempty ((tilde (R := CommRingCat.of R) (ModuleCat.of R M)).restrict (specBasicOpen R f).ι ≅
        SheafOfModules.free.{u} (ULift (Fin r))) ↔
      Nonempty (Module.Basis (Fin r) (Localization.Away f)
        (LocalizedModule (Submonoid.powers f) M)) :=
  (nonempty_tilde_restrict_basicOpen_iso_free_iff_basis R M f _).trans
    ⟨Nonempty.map (·.reindex Equiv.ulift), Nonempty.map (·.reindex Equiv.ulift.symm)⟩

/-- Let `P` be a property of sets. Every point of `Spec R` has a neighbourhood on which `M^~` is
free on a set with `P` if and only if `Spec R` is covered by opens `D(f i)` such that `M_{f i}` has
a basis indexed by such a set. -/
theorem forall_exists_tilde_restrict_iso_free_iff (P : Type u → Prop) :
    (∀ x : Spec (CommRingCat.of R), ∃ (U : (Spec (CommRingCat.of R)).Opens) (_ : x ∈ U)
        (I : Type u) (_ : P I), Nonempty
          ((tilde (R := CommRingCat.of R) (ModuleCat.of R M)).restrict U.ι ≅
            SheafOfModules.free.{u} I)) ↔
      ∃ (ι : Type u) (f : ι → R), Ideal.span (Set.range f) = ⊤ ∧
        ∀ i, ∃ (I : Type u) (_ : P I), Nonempty (Module.Basis I (Localization.Away (f i))
          (LocalizedModule (Submonoid.powers (f i)) M)) := by
  constructor
  · intro h
    choose U hU I hI e using h
    have hD (x : Spec (CommRingCat.of R)) : ∃ f : R, x ∈ specBasicOpen R f ∧
        specBasicOpen R f ≤ U x := by
      obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hx, hf⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open (hU x) (U x).2
      exact ⟨f, hx, hf⟩
    choose f hf hfU using hD
    refine ⟨Spec (CommRingCat.of R), f, ?_, fun x ↦ ⟨I x, hI x, ?_⟩⟩
    · rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
      exact top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hf x⟩
    · obtain ⟨e⟩ := e x
      let j := (Spec (CommRingCat.of R)).homOfLE (hfU x)
      refine (nonempty_tilde_restrict_basicOpen_iso_free_iff_basis R M (f x) (I x)).1 ⟨?_⟩
      exact (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι _ (hfU x)).symm).app _ ≪≫
        (Scheme.Modules.restrictFunctorComp j (U x).ι).app _ ≪≫
        (Scheme.Modules.restrictFunctor j).mapIso e ≪≫
          Scheme.Modules.restrictFunctorObjFreeIso j (I x)
  · rintro ⟨ι, f, hf, h⟩ x
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff] at hf
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hf ▸ Opens.mem_top x)
    obtain ⟨I, hI, b⟩ := h i
    exact ⟨specBasicOpen R (f i), hi, I, hI,
      (nonempty_tilde_restrict_basicOpen_iso_free_iff_basis R M (f i) I).2 b⟩

/-- **Stacks 05JM (2).** The sheaf `M^~` is finite locally free if and only if `M` is. -/
@[stacks 05JM, ega "III 7.9.1" "M proj f.t. <=> M~ l.f."]
theorem isFiniteLocallyFree_tilde_iff :
    (tilde (R := CommRingCat.of R) (ModuleCat.of R M)).IsFiniteLocallyFree ↔
      Module.IsFiniteLocallyFree R M := by
  refine (forall_exists_tilde_restrict_iso_free_iff R M Finite).trans <| exists₂_congr fun ι f ↦
    and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun ⟨I, _, ⟨b⟩⟩ ↦ ⟨.of_basis b, .of_basis b⟩, ?_⟩
  rintro ⟨_, _⟩
  exact ⟨_, inferInstance, ⟨Module.Free.chooseBasis (Localization.Away (f i)) _⟩⟩

/-- The sheaf `M^~` is finite locally free of rank `r` if and only if `M` is. -/
theorem isFiniteLocallyFreeOfRank_tilde_iff (r : ℕ) :
    (tilde (R := CommRingCat.of R) (ModuleCat.of R M)).IsFiniteLocallyFreeOfRank r ↔
      Module.IsFiniteLocallyFreeOfRank R M r := by
  have h := forall_exists_tilde_restrict_iso_free_iff R M (· = ULift (Fin r))
  simp only [exists_prop, exists_eq_left] at h
  refine .trans (by simp only [Scheme.Modules.IsFiniteLocallyFreeOfRank, exists_prop]) (h.trans ?_)
  exact exists₂_congr fun ι f ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦
    ⟨Nonempty.map (·.reindex Equiv.ulift), Nonempty.map (·.reindex Equiv.ulift.symm)⟩

end Tilde

end AlgebraicGeometry
