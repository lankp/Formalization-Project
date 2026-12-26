/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.CohomologyGrowth
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedSupport
import FourierMukai.Tags.Attribute
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
import StacksFrontier.Algebra.Homology.DerivedCategory.CanonicalDeltaFunctor
import StacksFrontier.AlgebraicGeometry.AmpleCohomologicalCriterion.Twist
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.Coherence
import StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemHom
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohomologyComparison
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExactSingleRight
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.LeftTExactness
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Topology.Sheaves.Cohomology.KFlat.OnARingedSpace

/-!
# Growth of the hypercohomology of the twists of a bounded coherent complex

Let $X$ be a proper scheme over a field $k$, $L$ an invertible module and
$E \in D^b_{\mathrm{coh}}(X)$ with $\dim\operatorname{Supp}(E) \leq d$.  Then
$\dim_k H^i(X, E \otimes^{\mathbf{L}} L^{\otimes m}) = O(m^d)$ as $m \to \infty$, for every
$i \in \mathbb{Z}$: [Lan26l, Lemma 5.4].

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorRight`: the functor $- \otimes M$ on modules.
* `AlgebraicGeometry.derivedTensorSingleIso`: $E \otimes^{\mathbf{L}} M[0] \cong E \otimes M$
  for an invertible module `M`.
* `AlgebraicGeometry.twistHypercohomology`: the functor $E \mapsto H^i(X, E \otimes M)$.

## Main results

* `AlgebraicGeometry.finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow`: Lemma 5.4.
* `AlgebraicGeometry.twistHypercohomologySingleFunctorObjIsoCohomologyOverField`:
  $H^i(X, G[-b] \otimes M) \cong H^{i-b}(X, G \otimes M)$ for a module `G`.

## Implementation notes

The derived category of `X.Modules` is taken in the model `HasDerivedCategory.standard`, in
which AxiomMath's derived tensor product and `AlgebraicGeometry.boundedCoherentDerived` are used;
the derived global sections `AlgebraicGeometry.derivedGlobalSectionsOver` are defined for every
model.

The statement for complexes follows from the one for coherent modules
(`AlgebraicGeometry.isBigO_finrank_cohomologyOverField_tensorPow`) by induction on the number of
nonzero cohomology sheaves, with the truncation triangles: since `L^{⊗ m}` is invertible,
$E \otimes^{\mathbf{L}} L^{\otimes m}$ is the exact functor $- \otimes L^{\otimes m}$ applied
to `E`, and $H^i(X, - \otimes L^{\otimes m})$ is a homological functor.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.4.
-/

open CategoryTheory CategoryTheory.Limits Asymptotics Filter Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The functor $- \otimes_{\mathcal{O}_X} M$ on $\mathcal{O}_X$-modules, for AxiomMath's tensor
product of sheaves of modules.  An abbreviation, so that statements about it are statements
about `Stacks.SheafOfModules.Tensor.sheafTensor`. -/
noncomputable abbrev Scheme.Modules.tensorRight (M : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj M

/-- The functor $- \otimes_{\mathcal{O}_X} M$ is additive: AxiomMath's
`Stacks.AmpleCohomologicalCriterion.additive_tensorRight`, for the sheaf of rings `X.sheaf`. -/
instance Scheme.Modules.instAdditiveTensorRight (M : X.Modules) :
    (Scheme.Modules.tensorRight M).Additive :=
  Stacks.AmpleCohomologicalCriterion.additive_tensorRight X M

/-- The functor $- \otimes_{\mathcal{O}_X} M$ is an equivalence for an invertible module `M`:
AxiomMath's `Stacks.AmpleCohomologicalCriterion.isEquivalence_tensorRight`, for the sheaf of rings
`X.sheaf`. -/
instance Scheme.Modules.instIsEquivalenceTensorRight (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] : (Scheme.Modules.tensorRight M).IsEquivalence :=
  Stacks.AmpleCohomologicalCriterion.isEquivalence_tensorRight X M

/-- The derived tensor product with an invertible module `M` placed in degree zero is the exact
functor $- \otimes M$ applied degreewise: $E \otimes^{\mathbf{L}} M[0] \cong E \otimes M$
(AxiomMath's `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.singleRightIsoOfExact`). -/
noncomputable def derivedTensorSingleIso (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (E : DerivedCategory X.Modules) :
    ((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M) ≅
      (Scheme.Modules.tensorRight M).mapDerivedCategory.obj E :=
  Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.singleRightIsoOfExact
    ⟨TopologicalSpace.Opens X, Opens.grothendieckTopology X, X.sheaf⟩
    (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf) M
    (Scheme.Modules.tensorRight M) (hFa := inferInstanceAs (Scheme.Modules.tensorRight M).Additive)
    (hFl := inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.tensorRight M)))
    (hFc := inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.tensorRight M))) rfl E

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-- **$H^n(X, G[0]) \cong H^n(X, G)$**, naturally in the module `G`: the cohomology of the
derived global sections of a module placed in degree zero is its sheaf cohomology.  This is
AxiomMath's `AlgebraicGeometry.hypercohomologySingleIsoCohomologyOverField`, which is stated for
another model of the derived category, with the same proof. -/
noncomputable def singleCompDerivedGlobalSectionsOverCompHomologyIso (n : ℕ) :
    DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} k) (n : ℤ) ≅
      cohomologyOverFieldFunctor k f n :=
  let G : ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))) ⥤ ModuleCat.{u} k :=
    ModuleCat.restrictScalars.{u} ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  haveI : G.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  haveI : PreservesFiniteLimits G :=
    StacksDraft.PseudoCoherence.restrictScalars_preservesFiniteLimits _
  haveI : PreservesFiniteColimits G :=
    StacksDraft.PseudoCoherence.restrictScalars_preservesFiniteColimits _
  let H : SheafOfModules.{u} X.ringCatSheaf ⥤ ModuleCat.{u} k := globalSectionsOver f
  haveI : H.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  Stacks.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived (globalSectionsOver f)
      (derivedGlobalSectionsOver f) (derivedGlobalSectionsOverUnit f)
      (Scheme.Modules.exists_quasiIso_isKInjective X) n ≪≫
    (Stacks.Cohomology.ModuleComparison.rightDerivedCompIso
      (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))) G
      H (globalSectionsOverAppLEIso f) n).symm

/-- The cohomology of the derived global sections of a shift: $H^i(X, Y[-b]) \cong
H^{i-b}(X, Y)$. -/
noncomputable def homologyDerivedGlobalSectionsOverShiftIso (Y : DerivedCategory X.Modules)
    (b i i' : ℤ) (h : -b + i = i') :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
        ((derivedGlobalSectionsOver f).obj (Y⟦-b⟧)) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i').obj
        ((derivedGlobalSectionsOver f).obj Y) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).mapIso
      (((derivedGlobalSectionsOver f).commShiftIso (-b)).app Y) ≪≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) 0).shiftIso (-b) i i' h).app
      ((derivedGlobalSectionsOver f).obj Y)

variable (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]

/-- The functor $E \mapsto H^i(X, E \otimes M)$ on the derived category of a scheme over `k`, for
an invertible module `M`: tensor degreewise with `M`, take derived global sections, then
cohomology in degree `i`.  An abbreviation for the composite. -/
noncomputable abbrev twistHypercohomology (i : ℤ) : DerivedCategory X.Modules ⥤ ModuleCat.{u} k :=
  (Scheme.Modules.tensorRight M).mapDerivedCategory ⋙ derivedGlobalSectionsOver f ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} k) i

/-- On a module `G` placed in degree `b`, the functor $H^i(X, - \otimes M)$ is the cohomology of
the derived global sections of $(G \otimes M)[0]$ in degree $i - b$. -/
noncomputable def twistHypercohomologySingleFunctorObjIso (G : X.Modules) (b i i' : ℤ)
    (h : -b + i = i') :
    (twistHypercohomology k f M i).obj ((DerivedCategory.singleFunctor X.Modules b).obj G) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i').obj
        ((derivedGlobalSectionsOver f).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            ((Scheme.Modules.tensorRight M).obj G))) :=
  (derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).mapIso
      (((Scheme.Modules.tensorRight M).mapDerivedCategorySingleFunctor b).app G ≪≫
        (((DerivedCategory.singleFunctors X.Modules).shiftIso (-b) b 0 (by lia)).app
          ((Scheme.Modules.tensorRight M).obj G)).symm) ≪≫
    homologyDerivedGlobalSectionsOverShiftIso k f _ b i i' h

/-- For a module `G` placed in degree `b` and $i = b + q$ with $q \geq 0$,
$H^i(X, G[-b] \otimes M) \cong H^q(X, G \otimes M)$. -/
noncomputable def twistHypercohomologySingleFunctorObjIsoCohomologyOverField (G : X.Modules)
    (b i : ℤ) (q : ℕ) (h : b + q = i) :
    (twistHypercohomology k f M i).obj ((DerivedCategory.singleFunctor X.Modules b).obj G) ≅
      cohomologyOverField k f ((Scheme.Modules.tensorRight M).obj G) q :=
  twistHypercohomologySingleFunctorObjIso k f M G b i q (by lia) ≪≫
    (singleCompDerivedGlobalSectionsOverCompHomologyIso k f q).app
      ((Scheme.Modules.tensorRight M).obj G)

/-- For a module `G` placed in degree `b` and $i < b$, $H^i(X, G[-b] \otimes M) = 0$. -/
theorem isZero_twistHypercohomology_singleFunctor_obj (G : X.Modules) (b i : ℤ) (h : i < b) :
    IsZero ((twistHypercohomology k f M i).obj
      ((DerivedCategory.singleFunctor X.Modules b).obj G)) := by
  have : ((derivedGlobalSectionsOver (A := k) f).obj ((DerivedCategory.singleFunctor X.Modules
      0).obj ((Scheme.Modules.tensorRight M).obj G))).IsGE 0 :=
    Stacks.DerivedFunctor.isGE_totalRightDerived_obj (globalSectionsOver f) _ 0
  exact (DerivedCategory.isZero_of_isGE _ 0 (-b + i) (by lia)).of_iso
    (twistHypercohomologySingleFunctorObjIso k f M G b i (-b + i) rfl)

section Growth

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (d : ℕ)

/-- The bound of [Lan26l, Lemma 5.4] for an object `K` of the derived category: all the
$H^i(X, K \otimes L^{\otimes m})$ are finite-dimensional, and their dimensions are $O(m^d)$. -/
private def HasTwistGrowth (K : DerivedCategory X.Modules) : Prop :=
  ∀ i : ℤ,
    (∀ m : ℕ, Module.Finite k
      ((twistHypercohomology k f (Stacks.Ample.tensorPowModule X L m) i).obj K)) ∧
    (fun m : ℕ ↦ (Module.finrank k
      ((twistHypercohomology k f (Stacks.Ample.tensorPowModule X L m) i).obj K) : ℝ)) =O[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ d

/-- The bound is invariant under isomorphisms. -/
private theorem HasTwistGrowth.of_iso {K K' : DerivedCategory X.Modules} (e : K ≅ K')
    (h : HasTwistGrowth k f L d K) : HasTwistGrowth k f L d K' := fun i ↦ by
  have e' (m : ℕ) := ((twistHypercohomology k f (Stacks.Ample.tensorPowModule X L m) i).mapIso
    e).toLinearEquiv
  refine ⟨fun m ↦ ?_, (h i).2.congr_left fun m ↦ congrArg Nat.cast (e' m).finrank_eq⟩
  have := (h i).1 m
  exact Module.Finite.equiv (e' m)

/-- The bound for the middle term of a distinguished triangle follows from the bound for the two
other terms. -/
private theorem HasTwistGrowth.of_distinguished
    (T : Pretriangulated.Triangle (DerivedCategory X.Modules))
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (h₁ : HasTwistGrowth k f L d T.obj₁)
    (h₃ : HasTwistGrowth k f L d T.obj₃) : HasTwistGrowth k f L d T.obj₂ := fun i ↦ by
  have hex (m : ℕ) : Function.Exact
      ((twistHypercohomology k f (Stacks.Ample.tensorPowModule X L m) i).map T.mor₁).hom
      ((twistHypercohomology k f (Stacks.Ample.tensorPowModule X L m) i).map T.mor₂).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((twistHypercohomology k f (Stacks.Ample.tensorPowModule X L m) i).map_distinguished_exact
        T hT)
  refine ⟨fun m ↦ ?_, IsBigO.natCast_of_le_add (fun m ↦ ?_) (h₁ i).2 (h₃ i).2⟩
  · have := (h₁ i).1 m
    have := (h₃ i).1 m
    exact Module.finiteDimensional_of_exact _ _ (hex m)
  · have := (h₁ i).1 m
    have := (h₃ i).1 m
    exact Module.finrank_le_add_of_exact (hex m)

/-- The bound for a coherent module with support of dimension at most `d`, placed in any degree:
the coherent case of [Lan26l, Lemma 5.4]. -/
private theorem hasTwistGrowth_singleFunctor_obj [IsProper f] (G : X.Modules) [G.IsCoherent]
    (hG : topologicalKrullDim (SheafOfModules.supp G) ≤ (d : WithBot ℕ∞)) (b : ℤ) :
    HasTwistGrowth k f L d ((DerivedCategory.singleFunctor X.Modules b).obj G) := fun i ↦ by
  by_cases h : b ≤ i
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, b + q = i := ⟨(i - b).toNat, by lia⟩
    have e (m : ℕ) := (twistHypercohomologySingleFunctorObjIsoCohomologyOverField k f
      (Stacks.Ample.tensorPowModule X L m) G b i q hq).toLinearEquiv
    refine ⟨fun m ↦ ?_, (isBigO_finrank_cohomologyOverField_tensorPow k f L G d hG q).congr_left
      fun m ↦ congrArg Nat.cast (e m).finrank_eq.symm⟩
    have : SheafOfModules.IsCoherent
        ((Scheme.Modules.tensorRight (Stacks.Ample.tensorPowModule X L m)).obj G) :=
      isCoherent_tensorSheaf_invertible (fun _ : Fin 1 ↦ Stacks.Ample.tensorPowModule X L m) G
        ‹_› 0
    have := finiteDimensional_cohomologyOverField_of_isProper k f
      ((Scheme.Modules.tensorRight (Stacks.Ample.tensorPowModule X L m)).obj G) q
    exact Module.Finite.equiv (e m).symm
  · have hz (m : ℕ) := ModuleCat.subsingleton_of_isZero
      (isZero_twistHypercohomology_singleFunctor_obj k f (Stacks.Ample.tensorPowModule X L m) G b
        i (by lia))
    refine ⟨fun m ↦ ?_, (isBigO_zero _ _).congr_left fun m ↦ ?_⟩
    · have := hz m
      infer_instance
    · have := hz m
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- The bound for an object with cohomology in one degree `b`, coherent with support of dimension
at most `d`. -/
private theorem hasTwistGrowth_of_isGE_of_isLE [IsProper f] (K : DerivedCategory X.Modules)
    (b : ℤ) [K.IsGE b] [K.IsLE b]
    (hcoh : SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules b).obj K))
    (hdim : topologicalKrullDim (SheafOfModules.supp
      ((DerivedCategory.homologyFunctor X.Modules b).obj K)) ≤ (d : WithBot ℕ∞)) :
    HasTwistGrowth k f L d K := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K b
  let eY : (DerivedCategory.homologyFunctor X.Modules b).obj K ≅ Y :=
    (DerivedCategory.homologyFunctor X.Modules b).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules b).app Y
  have := hcoh
  have : Y.IsCoherent := Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso eY.symm
  exact HasTwistGrowth.of_iso k f L d e.symm (hasTwistGrowth_singleFunctor_obj k f L d Y
    (SheafOfModules.supp_eq_of_iso eY ▸ hdim) b)

section Truncation

variable (K : DerivedCategory X.Modules) (b j : ℤ)

/-- The truncation triangle of `K` at `b` induces $H^j(\tau_{<b}K) \cong H^j(K)$ for $j < b$. -/
private noncomputable def homologyTriangleLTGEObj₁Iso (hj : j < b) :
    (DerivedCategory.homologyFunctor X.Modules j).obj
        ((DerivedCategory.TStructure.t.triangleLTGE b).obj K).obj₁ ≅
      (DerivedCategory.homologyFunctor X.Modules j).obj K :=
  let T := (DerivedCategory.TStructure.t.triangleLTGE b).obj K
  have : IsIso ((DerivedCategory.homologyFunctor X.Modules j).map T.mor₁) := isIso_homology_mor₁ T
    (DerivedCategory.TStructure.t.triangleLTGE_distinguished b K) j
    (DerivedCategory.isZero_of_isGE T.obj₃ b j hj)
    (DerivedCategory.isZero_of_isGE T.obj₃ b (j - 1) (by lia))
  (asIso ((DerivedCategory.homologyFunctor X.Modules j).map T.mor₁) :)

/-- The truncation triangle of `K` at `b` induces $H^j(K) \cong H^j(\tau_{\geq b}K)$ for
$b \leq j$. -/
private noncomputable def homologyTriangleLTGEObj₃Iso (hj : b ≤ j) :
    (DerivedCategory.homologyFunctor X.Modules j).obj K ≅
      (DerivedCategory.homologyFunctor X.Modules j).obj
        ((DerivedCategory.TStructure.t.triangleLTGE b).obj K).obj₃ :=
  let T := (DerivedCategory.TStructure.t.triangleLTGE b).obj K
  have : IsIso ((DerivedCategory.homologyFunctor X.Modules j).map T.mor₂) := isIso_homology_mor₂ T
    (DerivedCategory.TStructure.t.triangleLTGE_distinguished b K) j
    (DerivedCategory.isZero_of_isLE T.obj₁ (b - 1) j (by lia))
    (DerivedCategory.isZero_of_isLE T.obj₁ (b - 1) (j + 1) (by lia))
  (asIso ((DerivedCategory.homologyFunctor X.Modules j).map T.mor₂) :)

end Truncation

open Stacks.AlgebraicGeometry.CoherentDevissage in
/-- The bound for an object whose cohomology is coherent with support of dimension at most `d` and
concentrated in degrees `[b - N, b]`, by induction on `N` with the truncation triangles. -/
private theorem hasTwistGrowth_of_amplitude [IsProper f] (N : ℕ) (K : DerivedCategory X.Modules)
    (b : ℤ)
    (hcoh : ∀ j : ℤ, SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor X.Modules j).obj K))
    (hdim : ∀ j : ℤ, topologicalKrullDim (SheafOfModules.supp
      ((DerivedCategory.homologyFunctor X.Modules j).obj K)) ≤ (d : WithBot ℕ∞))
    (hhigh : ∀ j : ℤ, b < j → IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj K))
    (hlow : ∀ j : ℤ, j < b - N → IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj K)) :
    HasTwistGrowth k f L d K := by
  induction N generalizing K b with
  | zero =>
    have : K.IsGE b := (DerivedCategory.isGE_iff K b).2 fun i hi ↦ hlow i (by simpa using hi)
    have : K.IsLE b := (DerivedCategory.isLE_iff K b).2 hhigh
    exact hasTwistGrowth_of_isGE_of_isLE k f L d K b (hcoh b) (hdim b)
  | succ N ih =>
    let T := (DerivedCategory.TStructure.t.triangleLTGE b).obj K
    have hA (j : ℤ) (hj : b ≤ j) :
        IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj T.obj₁) :=
      DerivedCategory.isZero_of_isLE T.obj₁ (b - 1) j (by lia)
    refine HasTwistGrowth.of_distinguished k f L d T
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished b K)
      (ih T.obj₁ (b - 1) (fun j ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ hA j (by lia)) fun j hj ↦ ?_) ?_
    · rcases lt_or_ge j b with hj | hj
      · have := hcoh j
        exact isCoherent_of_iso (homologyTriangleLTGEObj₁Iso K b j hj)
      · exact SheafOfModules.isCoherent_of_isZero (hA j hj)
    · rcases lt_or_ge j b with hj | hj
      · exact SheafOfModules.supp_eq_of_iso (homologyTriangleLTGEObj₁Iso K b j hj) ▸ hdim j
      · rw [(topologicalKrullDim_supp_eq_bot_iff _).2
          (SheafOfModules.supp_eq_empty_of_isZero (hA j hj))]
        exact bot_le
    · exact (hlow j (by push_cast at hj ⊢; lia)).of_iso
        (homologyTriangleLTGEObj₁Iso K b j (by lia))
    · have : T.obj₃.IsLE b := (DerivedCategory.isLE_iff T.obj₃ b).2 fun i hi ↦
        (hhigh i hi).of_iso (homologyTriangleLTGEObj₃Iso K b i hi.le).symm
      have := hcoh b
      exact hasTwistGrowth_of_isGE_of_isLE k f L d T.obj₃ b
        (isCoherent_of_iso (homologyTriangleLTGEObj₃Iso K b b le_rfl).symm)
        (SheafOfModules.supp_eq_of_iso (homologyTriangleLTGEObj₃Iso K b b le_rfl) ▸ hdim b)

/-- **Lemma 5.4** (`lem:proper_field_estimates_cohomology`).  Let `X` be a proper scheme over a
field `k`, `L` an invertible `𝒪_X`-module and `E` an object of $D^b_{\mathrm{coh}}(X)$ with
$\dim\operatorname{Supp}(E) \leq d$.  Then, for every $i \in \mathbb{Z}$,
the vector spaces $H^i(X, E \otimes^{\mathbf{L}} L^{\otimes m})$ are finite-dimensional, and
$\dim_k H^i(X, E \otimes^{\mathbf{L}} L^{\otimes m}) = O(m^d)$ as $m \to \infty$.

Source statement: "Consider a proper $k$-scheme $X$. Suppose $\mathcal{L}$ is an invertible
$\mathcal{O}_X$-module and $E\in D^b_{\operatorname{coh}}(X)$ satisfies
$\dim\operatorname{Supp}(E)\leq d$ for some integer $d\geq 0$. Then, for every
$i\in\mathbb{Z}$, $\dim_k H^i(X,E\otimes_{\mathcal{O}_X}^{\mathbf{L}}\mathcal{L}^{\otimes m})
=O(m^d)$ as $m\to\infty$."

This is the printed statement: $D^b_{\mathrm{coh}}(X)$ is AxiomMath's
`AlgebraicGeometry.boundedCoherentDerived`, the support is
`AlgebraicGeometry.Scheme.Modules.derivedSupp`, the derived tensor product is
`Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor`, $L^{\otimes m}$ is
`Stacks.Ample.tensorPowModule` placed in degree zero, and $H^i(X, -)$ is the cohomology of
`AlgebraicGeometry.derivedGlobalSectionsOver`; the derived category of `X` is taken in its
standard model.

The proof passes from coherent modules
(`AlgebraicGeometry.isBigO_finrank_cohomologyOverField_tensorPow`) to complexes by the truncation
triangles. -/
@[paper Lan26l "lem:proper_field_estimates_cohomology"]
theorem finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow [IsProper f]
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hd : topologicalKrullDim (Scheme.Modules.derivedSupp E) ≤ (d : WithBot ℕ∞)) (i : ℤ) :
    (∀ m : ℕ, Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (Stacks.Ample.tensorPowModule X L m)))))) ∧
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (Stacks.Ample.tensorPowModule X L m))))) : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ d := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hcoh⟩ := hE
  have h := hasTwistGrowth_of_amplitude k f L d (b - a).toNat E b hcoh
    (fun j ↦ (topologicalKrullDim_le_of_subset
      (Scheme.Modules.supp_homologyFunctor_obj_subset_derivedSupp E j)).trans hd)
    hb fun j hj ↦ ha j (by lia)
  have e (m : ℕ) := ((derivedGlobalSectionsOver f ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).mapIso
      (derivedTensorSingleIso (Stacks.Ample.tensorPowModule X L m) E)).toLinearEquiv
  exact ⟨fun m ↦ @Module.Finite.equiv _ _ _ _ _ _ _ _ ((h i).1 m) (e m).symm,
    (h i).2.congr_left fun m ↦ congrArg Nat.cast (e m).finrank_eq.symm⟩

end Growth

end AlgebraicGeometry
