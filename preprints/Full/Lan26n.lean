/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.GorensteinLocus.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.InducedStalkEquiv.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Equiv.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.SwapKernel.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationFamily.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationTransform.Defs
import SchemeTheory.Schemes.GraphSection.Defs
import Preliminaries.Categories.Monoidal.Cartesian.Translation.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.KernelBifunctors.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf.Defs
import SchemeTheory.Varieties.FunctionField.AffineChart.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift.Defs
import SchemeTheory.Schemes.Modules.GenericSheaf.Defs
import SchemeTheory.Schemes.Modules.GenericSheaf.Subsheaf.Defs
import SchemeTheory.Schemes.Modules.StalkImage.Defs
import SchemeTheory.GroupoidSchemes.ProductOfPoints.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
import SchemeTheory.Varieties.BirationalForms.Defs
import SchemeTheory.Varieties.BirationalForms.Pushforward.Defs
import SchemeTheory.Varieties.CanonicalForms.Defs
import SchemeTheory.Varieties.FormGerm.Defs
import SchemeTheory.Varieties.RegularForms.Defs
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.EvalOne.Defs
import Preliminaries.CommutativeAlgebra.Kaehler.IntegralForms.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel.Defs
import SchemeTheory.ToricSchemes.BaseChange.Defs
import SchemeTheory.ToricSchemes.Fans.Defs
import SchemeTheory.ToricSchemes.EquivariantTransfer.Defs
import SchemeTheory.ToricSchemes.FieldDescent.Defs
import SchemeTheory.ToricSchemes.RayGenerator.Defs
import SchemeTheory.ToricSchemes.StableOpen.Defs
import SchemeTheory.ToricSchemes.StableOpen.ModObj.Defs
import SchemeTheory.ToricSchemes.StableOpen.Smul.Defs
import SchemeTheory.ToricSchemes.TorusForm.Character.Defs
import SchemeTheory.ToricSchemes.TorusForm.Defs
import SchemeTheory.ToricSchemes.Variety.Defs
import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth

/-!
# The numbered results of [Lan26n] proved in the third tier

Each numbered result of [Lan26n], stated against the vocabulary of the `Defs.lean` files it imports
and proved by `sorry`: the challenge of Lake's comparator `comparator/Full/Lan26n.json`, whose
solution is `test/Comparator/Full/Lan26n.lean`.  A theorem is named after the label of
its result.  The results not stated are listed, with the reason, in `preprints/Lan26n.todo`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

/-! ## Preliminaries (Section 2) -/

section

open AlgebraicGeometry CategoryTheory DCAG.Duality TopologicalSpace
attribute [local instance] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- **Lemma 2.1 (1, first claim)** (`lem:dualizing`).

Source statement: "For a closed point $z$ of $Z$, the stalk of $f^!
\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is a normalized dualizing complex of
$\mathcal{O}_{Z,z}$."

**The stalks at the closed points are normalized.**  At a closed point $z$ of $Z$, the derived
stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is a normalized dualizing complex of
$\mathcal{O}_{Z,z}$. -/
theorem lem_dualizing1_first_claim [IsLocallyNoetherian Z] {z : Z}
    (hz : IsClosed ({z} : Set Z)) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      ((derivedStalkFunctor z).obj (dualizingComplex f)) := by
  sorry

end

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
variable [IsLocallyNoetherian Z]

/-- **Lemma 2.1 (1, second claim)** (`lem:dualizing`).

Source statement: "Moreover, $Z$ is Gorenstein at $z$ if, and only if, this stalk is isomorphic to
$\mathcal{O}_{Z,z}[n]$ for some integer $n$."

**The Gorenstein points.**  At a point $z$ of $Z$, the ring $\mathcal{O}_{Z,z}$ is Gorenstein if
and only if the derived stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is isomorphic to
$\mathcal{O}_{Z,z}[n]$ for some integer $n$.
The point is not assumed to be closed. -/
theorem lem_dualizing1_second_claim (z : Z) :
    Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z) ↔
      ∃ n : ℤ, Nonempty ((derivedStalkFunctor z).obj (dualizingComplex f) ≅
        ((DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)))⟦n⟧) := by
  sorry

/-- **Lemma 2.1 (1, last claim)** (`lem:dualizing`).

Source statement: "In this case, $n$ is the Krull dimension of $\mathcal{O}_{Z,z}$."

**The shift at a Gorenstein closed point.**  If $z$ is a closed point of $Z$ and the derived
stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is isomorphic to $\mathcal{O}_{Z,z}[n]$,
then $n$ is the Krull dimension of $\mathcal{O}_{Z,z}$. -/
theorem lem_dualizing1_last_claim {z : Z} (hz : IsClosed ({z} : Set Z)) {n : ℤ}
    (e : (derivedStalkFunctor z).obj (dualizingComplex f) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)))⟦n⟧) :
    ∃ d : ℕ, ringKrullDim (Z.presheaf.stalk z) = d ∧ n = d := by
  sorry

/-- **Lemma 2.1 (2)** (`lem:dualizing`).

Source statement: "Assume that $Z$ is a variety of Krull dimension $d$. Denote by $U$ the
Gorenstein locus of $Z$. Then $\mathbf{L}(e_Z)^\ast \omega_Z$ is an invertible sheaf on $U$ placed
in degree zero, and $\mathbf{L}(e_Z)^\ast f^! \mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic
to $\mathbf{L}(e_Z)^\ast \omega_Z[d]$."

**The dualizing complex on the Gorenstein locus.**  Let $Z$ be a variety of dimension $d$ and
$e \colon U \to Z$ the inclusion of its Gorenstein locus.  Then $\mathbf{L}e^*\omega_Z$ is an
invertible sheaf in degree zero, and $\mathbf{L}e^*f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
isomorphic to $\mathbf{L}e^*\omega_Z[d]$. -/
theorem lem_dualizing2 [IsIntegral Z] :
    ∃ L : (fieldGorensteinLocus f).toScheme.Modules,
      DCAG.SheafOfModules.IsInvertible (fieldGorensteinLocus f).toScheme.presheaf
        (fieldGorensteinLocus f).toScheme.ringCatSheaf.2 L ∧
      Nonempty ((Scheme.Modules.derivedPullback (fieldGorensteinLocus f).ι).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f)) ≅
        (DerivedCategory.singleFunctor _ 0).obj L) ∧
      Nonempty ((Scheme.Modules.derivedPullback (fieldGorensteinLocus f).ι).obj
          (dualizingComplex f) ≅
        ((Scheme.Modules.derivedPullback (fieldGorensteinLocus f).ι).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj
            (dualizingSheaf f)))⟦(natDim Z : ℤ)⟧) := by
  sorry

/-- **Lemma 2.1 (3, first claim)** (`lem:dualizing`).

Source statement: "Assume that $Z$ is Cohen–Macaulay and equidimensional of Krull dimension $d$.
Then $f^! \mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic to $\omega_Z[d]$."

**The dualizing complex of an equidimensional Cohen--Macaulay scheme.**  If $Z$ is
Cohen--Macaulay and equidimensional of dimension $d$, then
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic to $\omega_Z[d]$. -/
theorem lem_dualizing3_first_claim
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) :
    Nonempty (dualizingComplex f ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f))⟦(natDim Z : ℤ)⟧) := by
  sorry

/-- **Lemma 2.1 (3, second claim)** (`lem:dualizing`).

Source statement: "For every point $z$ of $Z$, $\omega_{Z,z}[\dim \mathcal{O}_{Z,z}]$ is a
normalized dualizing complex of $\mathcal{O}_{Z,z}$."

**The stalks of the dualizing sheaf.**  If $Z$ is Cohen--Macaulay and equidimensional, then for
every point $z$ of $Z$ the complex $\omega_{Z,z}[\dim\mathcal{O}_{Z,z}]$ is a normalized dualizing
complex of $\mathcal{O}_{Z,z}$. -/
theorem lem_dualizing3_second_claim
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) (z : Z) {n : ℕ}
    (hn : ringKrullDim (Z.presheaf.stalk z) = n) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      (((DerivedCategory.singleFunctor _ 0).obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj (dualizingSheaf f)))⟦(n : ℤ)⟧) := by
  sorry

/-- **Lemma 2.1 (3, last claim)** (`lem:dualizing`).

Source statement: "If $\mathcal{O}_{Z,z}$ is a field, then $\omega_{Z,z}$ is a vector space of
dimension one over $\mathcal{O}_{Z,z}$."

If $Z$ is Cohen--Macaulay and equidimensional and $\mathcal{O}_{Z,z}$ is a field, then
$\omega_{Z,z}$ is a vector space of dimension one over $\mathcal{O}_{Z,z}$. -/
theorem lem_dualizing3_last_claim
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) {z : Z}
    (hz : IsField (Z.presheaf.stalk z)) :
    Module.finrank (Z.presheaf.stalk z)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj (dualizingSheaf f)) = 1 := by
  sorry

end

end

section

open CategoryTheory
attribute [local instance 10000] HasDerivedCategory.standard
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

section

variable {X Y : Scheme.{u}}

/-- **Lemma 2.2 (1)** (`lem:supports`).

Source statement: "For every morphism $g\colon Z^\prime \to Z$ of Noetherian schemes,
$\operatorname{Supp}(\mathbf{L}g^\ast A) = g^{-1}(\operatorname{Supp}(A))$."

For a morphism $g \colon Y \to X$ of Noetherian schemes and $E$ in $D^b_{\mathrm{coh}}(X)$,
$\operatorname{Supp}(Lg^*E) = g^{-1}(\operatorname{Supp}(E))$. -/
theorem lem_supports1 [IsNoetherian X] [IsNoetherian Y]
    (g : Y ⟶ X) {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived X E) :
    derivedSupp ((Scheme.Modules.derivedPullback g).obj E) = g ⁻¹' derivedSupp E := by
  sorry

end

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
    AlgebraicGeometry.Scheme.Modules
attribute [local instance] HasDerivedCategory.standard
universe w

section

variable {X : Scheme.{u}}

/-- **Lemma 2.2 (2)** (`lem:supports`).

Source statement: "If $\operatorname{Supp}(A)$ is the disjoint union of two nonempty closed
subsets, then $A$ is the direct sum of two nonzero objects."

Let $E$ be an object of $D^b_{\mathrm{coh}}(X)$ whose support is the disjoint union of two
nonempty closed subsets. Then $E$ is the direct sum of two nonzero objects of $D(X)$. -/
theorem lem_supports2 {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (hS0 : S.Nonempty) (hT0 : T.Nonempty) (hST : Disjoint S T) (h : derivedSupp E = S ∪ T) :
    ∃ E₁ E₂ : DerivedCategory X.Modules, ¬ IsZero E₁ ∧ ¬ IsZero E₂ ∧ Nonempty (E ≅ E₁ ⊞ E₂) := by
  sorry

/-- **Lemma 2.2 (3)** (`lem:supports`).

Source statement: "If $A$ is not zero and its endomorphism ring has no idempotents besides $0$ and
$1$, then $\operatorname{Supp}(A)$ is connected."

Let $E$ be a nonzero object of $D^b_{\mathrm{coh}}(X)$ whose endomorphism ring has no
idempotents besides $0$ and $1$. Then $\operatorname{Supp}(E)$ is connected. -/
theorem lem_supports3 {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E)
    (hid : ∀ p : End E, IsIdempotentElem p → p = 0 ∨ p = 1) :
    _root_.IsConnected (derivedSupp E) := by
  sorry

end

end

section

open CategoryTheory CategoryTheory.Limits
open DCAG.CompleteIntersection (skyscraperObj)
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
attribute [local instance] HasDerivedCategory.standard

section

variable {X : Scheme.{u}}

/-- **Lemma 2.3** (`lem:skyscraper`).

Source statement: "Let $Z$ be a Noetherian scheme and $A\in D^b_{\operatorname{coh}}(Z)$ a nonzero
object. Assume that $\operatorname{Supp}(A)$ is a finite set of closed points,
$\operatorname{Hom}(A, A[i]) = 0$ for all $i < 0$, and the endomorphism ring of $A$ is a field.
Then $A$ is isomorphic to $\mathbf{R}(\iota_z)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(z))}[m]$ for a closed point $z$ of $Z$ and an integer $m$."

Let $X$ be a Noetherian scheme and $E$ a nonzero object of $D^b_{\mathrm{coh}}(X)$ whose
support is a finite set of closed points. If $\operatorname{Hom}(E, E[i]) = 0$ for all $i < 0$ and
the endomorphism ring of $E$ is a field, then $E$ is isomorphic to
$R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}[m]$ for a closed point $x$ and an
integer $m$. -/
theorem lem_skyscraper [IsNoetherian X] (E : DerivedCategory X.Modules)
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E) (hfin : (derivedSupp E).Finite)
    (hcl : ∀ x ∈ derivedSupp E, IsClosed ({x} : Set X))
    (hneg : ∀ i : ℤ, i < 0 → ∀ g : E ⟶ E⟦i⟧, g = 0) (hEnd : IsField (End E)) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ ∃ m : ℤ, Nonempty (E ≅ (skyscraperObj X x)⟦m⟧) := by
  sorry

end

end

/-! ## Kernels (Section 3) -/

section

open AlgebraicGeometry CategoryTheory
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
variable [QuasiCompact f₂] [QuasiSeparated f₂]

/-- **Remark 3.2** (`eq:swap`).

Source statement: "Hence, the integral transform from $D_{\operatorname{qc}}(Y_2)$ to
$D_{\operatorname{qc}}(Y_1)$ with kernel $\mathbf{L}s^\ast A\in D_{\operatorname{qc}}(Y_2 \times_k
Y_1)$ satisfies $\Phi_{\mathbf{L}s^\ast A}(B) = \mathbf{R}(p_1 \circ s)_\ast (\mathbf{L}(p_2 \circ
s)^\ast B \otimes^{\mathbf{L}} \mathbf{L}s^\ast A) \cong \mathbf{R}(p_1)_\ast (\mathbf{L}(p_2)^\ast
B \otimes^{\mathbf{L}} A)$. This isomorphism is natural in $A$ and $B$."

The two sides are isomorphic as functors of the two variables $B$ and $A$, and the components are
those of `fourierMukaiSwapKernelIso`.  The base is any scheme, and $Y_2$ is quasi-compact and
quasi-separated over it. -/
theorem remark_3_2 :
    Nonempty (fourierMukaiBifunctor f₂ f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (swapKernelFunctor f₁
    f₂) ≅
      reverseTransformBifunctor f₁ f₂) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.IntegralTransform
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard
open DerivedCategoryB (derivedCategoryB)

section

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
variable {f₁ f₂} [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.3 (1)** (`prop:kernels`).

Source statement: "The kernel $E$ is relatively perfect over $Y_1$ and over $Y_2$."

**The kernel of an equivalence is relatively perfect** over $Y_1$ and over $Y_2$.
The base is a Noetherian scheme. -/
theorem prop_kernels1 : IsRelativelyPerfectOver (pullback.fst f₁ f₂) E ∧
    IsRelativelyPerfectOver (pullback.snd f₁ f₂) E := by
  sorry

/-- **Proposition 3.3 (2, right adjoint)** (`prop:kernels`).

Source statement: "A right adjoint of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^r}$, and a left adjoint
of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^\ell}$."

**The right adjoint of $\Phi_E$** on the complexes with quasi-coherent cohomology is
$\Phi_{\mathbf{L}s^*E^r}$. -/
theorem prop_kernels2_right_adjoint :
    ∃ (h : ∀ M : (derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)
          ((fourierMukai f₁ f₂ E).obj M.obj))
      (h' : ∀ M : (derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)
          ((fourierMukai f₂ f₁
            (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj M.obj)),
      Nonempty (fourierMukaiOn f₁ f₂ E _ _ h ⊣ fourierMukaiOn f₂ f₁ _ _ _ h') := by
  sorry

/-- **Proposition 3.3 (2, left adjoint)** (`prop:kernels`).

Source statement: "A right adjoint of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^r}$, and a left adjoint
of $\Phi_E$ is $\Phi_{\mathbf{L}s^\ast E^\ell}$."

**The left adjoint of $\Phi_E$** on the complexes with quasi-coherent cohomology is
$\Phi_{\mathbf{L}s^*E^\ell}$. -/
theorem prop_kernels2_left_adjoint :
    ∃ (h : ∀ M : (derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)
          ((fourierMukai f₁ f₂ E).obj M.obj))
      (h' : ∀ M : (derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)
          ((fourierMukai f₂ f₁
            (swapKernel f₁ f₂ (leftKernel f₁ f₂ E))).obj M.obj)),
      Nonempty (fourierMukaiOn f₂ f₁ _ _ _ h' ⊣ fourierMukaiOn f₁ f₂ E _ _ h) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory DCAG.FieldKernels
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.instQuasiCompactFstScheme

section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (g : X ⟶ Y) {h : X ⟶ Spec (.of k)}
  (f : Y ⟶ Spec (.of k)) [IsProper g] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated h] [LocallyOfFiniteType h] [QuasiCompact h]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- **Proposition 3.3 (2, last claim)** (`prop:kernels`).

Source statement: "Moreover, there exist isomorphisms $(p_2)^! \mathcal{O}_{Y_2} \cong
\mathbf{L}(p_1)^\ast (f_1)^! \mathcal{O}_{\operatorname{Spec}(k)}$ and $(p_1)^! \mathcal{O}_{Y_1}
\cong \mathbf{L}(p_2)^\ast (f_2)^! \mathcal{O}_{\operatorname{Spec}(k)}$."

**The twisted structure sheaves of the projections**: for proper schemes $Y_1$ and $Y_2$ over
a field $k$, $p_2^\times\mathcal{O}_{Y_2} \cong
\mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$ and $p_1^\times\mathcal{O}_{Y_1} \cong
\mathbf{L}p_2^*f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$ ([Stacks, Tag 0E9U]). -/
theorem prop_kernels2_last_claim {k : Type u} [Field k]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁]
    [IsProper f₂] :
    have := isNoetherian_of_locallyOfFiniteType f₁
    have := isNoetherian_of_locallyOfFiniteType f₂
    have := isNoetherian_of_locallyOfFiniteType (Limits.pullback.fst f₁ f₂)
    Nonempty ((Limits.pullback.snd f₁ f₂).twistedStructureSheaf.obj ≅
      (Scheme.Modules.derivedPullback (Limits.pullback.fst f₁ f₂)).obj (dualizingComplex f₁)) ∧
    Nonempty ((Limits.pullback.fst f₁ f₂).twistedStructureSheaf.obj ≅
      (Scheme.Modules.derivedPullback (Limits.pullback.snd f₁ f₂)).obj (dualizingComplex f₂)) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.IntegralTransform
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard
open DerivedCategoryB (derivedCategoryB)

section

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
variable {f₁ f₂} [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.3 (3, coherence of the right kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $E^r$ is bounded with coherent cohomology. -/
theorem prop_kernels3_coherence_of_right_kernel :
    boundedCoherentDerived _ (rightKernel f₁ f₂ E) := by
  sorry

/-- **Proposition 3.3 (3, coherence of the left kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $E^\ell$ is bounded with coherent cohomology. -/
theorem prop_kernels3_coherence_of_left_kernel :
    boundedCoherentDerived _ (leftKernel f₁ f₂ E) := by
  sorry

/-- **Proposition 3.3 (3, right kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $\mathbf{L}s^*E^r$ makes $Y_2$ and $Y_1$ Fourier–Mukai partners. -/
theorem prop_kernels3_right_kernel :
    IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) := by
  sorry

/-- **Proposition 3.3 (3, left kernel)** (`prop:kernels`).

Source statement: "We have $E^r, E^\ell\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$, and $Y_2$
and $Y_1$ are Fourier–Mukai partners given by $\mathbf{L}s^\ast E^r$ and by $\mathbf{L}s^\ast
E^\ell$."

The complex $\mathbf{L}s^*E^\ell$ makes $Y_2$ and $Y_1$ Fourier–Mukai partners. -/
theorem prop_kernels3_left_kernel :
    IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) := by
  sorry

/-- **Proposition 3.3 (3, quasi-inverse of the right kernel)** (`prop:kernels`).

Source statement: "Moreover, the restrictions of $\Phi_{\mathbf{L}s^\ast E^r}$ and
$\Phi_{\mathbf{L}s^\ast E^\ell}$ to $D^b_{\operatorname{coh}}(Y_2)$ are quasi-inverses of the
equivalence $\Phi_E$ from $D^b_{\operatorname{coh}}(Y_1)$ to $D^b_{\operatorname{coh}}(Y_2)$."

The restrictions of $\Phi_E$ and $\Phi_{\mathbf{L}s^*E^r}$ to the bounded complexes with
coherent cohomology are quasi-inverse. -/
theorem prop_kernels3_quasi_inverse_of_right_kernel :
    Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      (boundedCoherentDerived Y₁).ι) ∧
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (boundedCoherentDerived Y₂).ι) := by
  sorry

/-- **Proposition 3.3 (3, quasi-inverse of the left kernel)** (`prop:kernels`).

Source statement: "Moreover, the restrictions of $\Phi_{\mathbf{L}s^\ast E^r}$ and
$\Phi_{\mathbf{L}s^\ast E^\ell}$ to $D^b_{\operatorname{coh}}(Y_2)$ are quasi-inverses of the
equivalence $\Phi_E$ from $D^b_{\operatorname{coh}}(Y_1)$ to $D^b_{\operatorname{coh}}(Y_2)$."

The restrictions of $\Phi_E$ and $\Phi_{\mathbf{L}s^*E^\ell}$ to the bounded complexes with
coherent cohomology are quasi-inverse. -/
theorem prop_kernels3_quasi_inverse_of_left_kernel :
    Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ≅
      (boundedCoherentDerived Y₁).ι) ∧
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (boundedCoherentDerived Y₂).ι) := by
  sorry

/-- **Proposition 3.3 (3, right kernel relatively perfect)** (`prop:kernels`).

Source statement: "In particular, $E^r$ and $E^\ell$ are relatively perfect over $Y_1$ and over
$Y_2$."

The complex $E^r$ is relatively perfect over $Y_1$ and over $Y_2$. -/
theorem prop_kernels3_right_kernel_relatively_perfect :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) (rightKernel f₁ f₂ E) ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) (rightKernel f₁ f₂ E) := by
  sorry

/-- **Proposition 3.3 (3, left kernel relatively perfect)** (`prop:kernels`).

Source statement: "In particular, $E^r$ and $E^\ell$ are relatively perfect over $Y_1$ and over
$Y_2$."

The complex $E^\ell$ is relatively perfect over $Y_1$ and over $Y_2$. -/
theorem prop_kernels3_left_kernel_relatively_perfect :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) (leftKernel f₁ f₂ E) ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) (leftKernel f₁ f₂ E) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
  [LocallyOfFiniteType a]

/-- **Lemma 3.4 (first claim)** (`lem:transform-of-point`).

Source statement: "Then $p_2 \circ \iota_z^\prime$ is finite, and there exists an isomorphism
$\Phi_E(\mathbf{R}(\iota_z)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong \mathbf{R}(p_2
\circ \iota_z^\prime)_\ast \mathbf{L}(\iota_z^\prime)^\ast E$."

For a closed point $z$ of a scheme $X$ locally of finite type over a field $k$, the projection
from $\operatorname{Spec}(\kappa(z)) \times_k Y$ to $Y$ is finite. -/
theorem lem_transform_of_point_first_claim {z : X} (hz : IsClosed ({z} : Set X)) :
    IsFinite (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) := by
  sorry

omit [LocallyOfFiniteType a] in
/-- **Lemma 3.4 (second claim)** (`lem:transform-of-point`).

Source statement: "Then $p_2 \circ \iota_z^\prime$ is finite, and there exists an isomorphism
$\Phi_E(\mathbf{R}(\iota_z)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong \mathbf{R}(p_2
\circ \iota_z^\prime)_\ast \mathbf{L}(\iota_z^\prime)^\ast E$."

**The transform of a closed point.** For a closed point $z$ of $X$ with inclusion
$\iota_z \colon \operatorname{Spec}(\kappa(z)) \to X$ and its base change $\iota_z'$ along $p_1$,
the isomorphism $\Phi_E(R(\iota_z)_*\mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong
R(p_2 \circ \iota_z')_*L(\iota_z')^*E$. -/
theorem lem_transform_of_point_second_claim {z : X} (hz : IsClosed ({z} : Set X))
    (E : DerivedCategory (pullback a b).Modules) :
    Nonempty ((fourierMukai a b E).obj (CompleteIntersection.skyscraperObj X z) ≅
      (Scheme.Modules.derivedPushforward (baseChangeInclusion a b (X.fromSpecResidueField z) ≫
        pullback.snd a b)).obj
        ((Scheme.Modules.derivedPullback (baseChangeInclusion a b (X.fromSpecResidueField z))).obj
          E)) := by
  sorry

/-- **Lemma 3.4 (last claim)** (`lem:transform-of-point`).

Source statement: "If $k$ is algebraically closed, then $p_2 \circ \iota_z^\prime$ is an
isomorphism."

If $k$ is algebraically closed, the projection from
$\operatorname{Spec}(\kappa(z)) \times_k Y$ to $Y$ is an isomorphism. -/
theorem lem_transform_of_point_last_claim [IsAlgClosed k] {z : X} (hz : IsClosed ({z} : Set X)) :
    IsIso (baseChangeInclusion a b (X.fromSpecResidueField z) ≫ pullback.snd a b) := by
  sorry

end

end

section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {Z : Scheme.{u}} (L : Z.Modules) (s : LocallyConstant Z ℤ)

/-- **Notation 3.5 (restriction to a level set)**.

Source statement: "For every integer $i$, the derived pullbacks of $\mathcal{L}[\varsigma]$ and
$\mathcal{L}[i]$ along the inclusion of the open subscheme $\varsigma^{-1}(i)$ into $Z$ are equal."

The restriction of $\mathcal{L}[\varsigma]$ to $\varsigma^{-1}(i)$ is the shift by $i$ of the
restriction of $\mathcal{L}$.  The equality of derived pullbacks is an isomorphism in
$D(\varsigma^{-1}(i))$; for $\mathcal{L}[i]$ it is `derivedPullbackSingleShiftIso`. -/
theorem notation_3_5_restriction_to_level_set (i : ℤ) :
    Nonempty ((Scheme.Modules.derivedPullback (levelSet s i).ι).obj (locallyConstantShift L s) ≅
      ((DerivedCategory.singleFunctor _ 0).obj ((restrictFunctor (levelSet s i).ι).obj L))⟦i⟧) := by
  sorry

/-- **Notation 3.5 (constant function)**.

Source statement: "In particular, if $\varsigma$ is constant with value $i$, then
$\mathcal{L}[\varsigma] = \mathcal{L}[i]$."

If $\varsigma$ is constant with value $i$, then
$\mathcal{L}[\varsigma] \cong \mathcal{L}[i]$.  The equality is an isomorphism in $D(Z)$. -/
theorem notation_3_5_constant_function {i : ℤ} (h : ∀ z, s z = i) :
    Nonempty (locallyConstantShift L s ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦i⟧) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CompleteIntersection (skyscraperObj)
open DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Z Y : Scheme.{u}} (a : Z ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a]

/-- **Lemma 3.6** (`lem:family`).

Source statement: "Assume that for every closed point $z$ of $Z$ there exist a closed point $y_z$
of $Y$ and an integer $m_z$ such that $\mathbf{L}(\iota_z^\prime)^\ast E \cong
\mathbf{R}(\iota_{y_z})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y_z))}[m_z]$. Then there exist
a morphism $g\colon Z \to Y$ over $k$, an invertible sheaf $\mathcal{L}$ on $Z$, and a locally
constant function $\varsigma$ on $Z$ with integer values such that $g(z) = y_z$ and $\varsigma(z) =
m_z$ for all closed points $z$ of $Z$, and $E \cong \mathbf{R}(\operatorname{id}_Z, g)_\ast
\mathcal{L}[\varsigma]$."

Let $k$ be an algebraically closed field, $Z$ a scheme of finite type over $k$, $Y$ a proper
scheme over $k$ and $E$ in $D^b_{\mathrm{coh}}(Z \times_k Y)$. If for every closed point $z$ of $Z$
the complex $L(\iota_z')^*E$ is $\mathcal{O}_{y_z}[m_z]$ for a closed point $y_z$ of $Y$ and an
integer $m_z$, then there are a morphism $g \colon Z \to Y$ over $k$, an invertible sheaf
$\mathcal{L}$ on $Z$ and a locally constant function $\varsigma$ on $Z$ with $g(z) = y_z$ and
$\varsigma(z) = m_z$ for all closed points $z$, and
$E \cong R(\operatorname{id}_Z, g)_*\mathcal{L}[\varsigma]$. -/
theorem lem_family [QuasiCompact a] [IsProper b]
    {E : DerivedCategory (pullback a b).Modules} (hE : boundedCoherentDerived _ E)
    (y : {z : Z // IsClosed ({z} : Set Z)} → Y) (hy : ∀ z, IsClosed ({y z} : Set Y))
    (m : {z : Z // IsClosed ({z} : Set Z)} → ℤ)
    (h : ∀ z, Nonempty ((Scheme.Modules.derivedPullback (fibreInclusion a b z.2)).obj E ≅
      (skyscraperObj Y (y z))⟦m z⟧)) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules) (s : LocallyConstant Z ℤ),
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      (∀ z, g z.1 = y z ∧ s z.1 = m z) ∧
      Nonempty (E ≅ (Scheme.Modules.derivedPushforward
        (pullback.lift (f := a) (g := b) (𝟙 Z) g (by simp [w]))).obj
        (Scheme.Modules.locallyConstantShift L s)) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory
attribute [local instance 10000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {Z₁ Z₂ Z₃ Z₄ : Scheme.{u}} (f₁ : Z₁ ⟶ Spec (.of k))
  (f₂ : Z₂ ⟶ Spec (.of k)) (f₃ : Z₃ ⟶ Spec (.of k)) (f₄ : Z₄ ⟶ Spec (.of k))
  [QuasiCompact f₁] [IsSeparated f₁] [QuasiCompact f₂] [IsSeparated f₂]
  [QuasiCompact f₃] [IsSeparated f₃] [QuasiCompact f₄] [IsSeparated f₄]

/-- **Lemma 3.8 (1)** (`lem:convolution`).

Source statement: "Let $k$ be a field. Suppose $Z_1$, $Z_2$, $Z_3$, and $Z_4$ are separated schemes
of finite presentation over $k$. Pick $E_i\in D_{\operatorname{qc}}(Z_i \times_k Z_{i+1})$ for
$i = 1, 2, 3$. […] There exists an isomorphism $E_3 \star (E_2 \star E_1) \cong (E_3 \star E_2)
\star E_1$ which is natural in $E_1$, $E_2$, and $E_3$."

The two sides are isomorphic as functors of the three variables $E_1$, $E_2$ and $E_3$.  The schemes
are quasi-compact and separated over $k$; they need not be of finite presentation. -/
theorem lem_convolution1 :
    Nonempty (bifunctorComp₁₂ (convolutionBifunctor f₁ f₂ f₃) (convolutionBifunctor f₁ f₃ f₄) ≅
      bifunctorComp₂₃ (convolutionBifunctor f₁ f₂ f₄) (convolutionBifunctor f₂ f₃ f₄)) := by
  sorry

/-- **Lemma 3.8 (2, first isomorphism)** (`lem:convolution`).

Source statement: "There exist isomorphisms $E_1 \star \mathbf{R}(\Delta_{Z_1})_\ast
\mathcal{O}_{Z_1} \cong E_1$ and $\mathbf{R}(\Delta_{Z_2})_\ast \mathcal{O}_{Z_2} \star E_1 \cong
E_1$ which are natural in $E_1$."

The functor $E_1 \mapsto E_1 \star \mathbf{R}(\Delta_{Z_1})_*\mathcal{O}_{Z_1}$ is isomorphic to
the identity. -/
theorem lem_convolution2_first_isomorphism :
    Nonempty ((convolutionBifunctor f₁ f₁ f₂).obj
      ⟨diagonalKernel f₁, isQuasicoherent_homology_diagonalKernel f₁⟩ ≅ 𝟭 _) := by
  sorry

/-- **Lemma 3.8 (2, second isomorphism)** (`lem:convolution`).

Source statement: "There exist isomorphisms $E_1 \star \mathbf{R}(\Delta_{Z_1})_\ast
\mathcal{O}_{Z_1} \cong E_1$ and $\mathbf{R}(\Delta_{Z_2})_\ast \mathcal{O}_{Z_2} \star E_1 \cong
E_1$ which are natural in $E_1$."

The functor $E_1 \mapsto \mathbf{R}(\Delta_{Z_2})_*\mathcal{O}_{Z_2} \star E_1$ is isomorphic to
the identity. -/
theorem lem_convolution2_second_isomorphism :
    Nonempty ((convolutionBifunctor f₁ f₂ f₂).flip.obj
      ⟨diagonalKernel f₂, isQuasicoherent_homology_diagonalKernel f₂⟩ ≅ 𝟭 _) := by
  sorry

/-- **Lemma 3.8 (3, composition)** (`lem:convolution`).

Source statement: "There exist isomorphisms $(\Phi_{E_2} \circ \Phi_{E_1})(A) \cong \Phi_{E_2 \star
E_1}(A)$ and $\Phi_{\mathbf{R}(\Delta_{Z_1})_\ast \mathcal{O}_{Z_1}}(A) \cong A$ which are natural
in $A\in D_{\operatorname{qc}}(Z_1)$, $E_1$, and $E_2$."

The two sides are isomorphic as functors of the three variables $A$, $E_1$ and $E_2$. -/
theorem lem_convolution3_composition :
    Nonempty (bifunctorComp₁₂ (fourierMukaiBifunctor f₁ f₂) (fourierMukaiBifunctor f₂ f₃) ≅
      bifunctorComp₂₃ (fourierMukaiBifunctor f₁ f₃) (convolutionBifunctor f₁ f₂ f₃)) := by
  sorry

/-- **Lemma 3.8 (3, diagonal)** (`lem:convolution`).

Source statement: "There exist isomorphisms $(\Phi_{E_2} \circ \Phi_{E_1})(A) \cong \Phi_{E_2 \star
E_1}(A)$ and $\Phi_{\mathbf{R}(\Delta_{Z_1})_\ast \mathcal{O}_{Z_1}}(A) \cong A$ which are natural
in $A\in D_{\operatorname{qc}}(Z_1)$, $E_1$, and $E_2$."

The integral transform with kernel $\mathbf{R}(\Delta_{Z_1})_*\mathcal{O}_{Z_1}$ is isomorphic to
the identity functor. -/
theorem lem_convolution3_diagonal :
    Nonempty ((fourierMukaiBifunctor f₁ f₁).flip.obj
      ⟨diagonalKernel f₁, isQuasicoherent_homology_diagonalKernel f₁⟩ ≅ 𝟭 _) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CompleteIntersection (derivedPushforwardStructureSheaf skyscraperObj)
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (b : Z ⟶ Spec (.of k)) [IsProper b]
  {E : DerivedCategory (pullback b b).Modules} (hE : boundedCoherentDerived _ E)
include hE
variable (hId : ∀ z : Z, IsClosed ({z} : Set Z) →
  Nonempty ((fourierMukai b b E).obj (skyscraperObj Z z) ≅ skyscraperObj Z z))
include hId

omit hId in
/-- **Lemma 3.9** (`lem:identity-kernel`).

Source statement: "Let $k$ be a field, $Z$ a proper scheme over $k$, and $E\in
D^b_{\operatorname{coh}}(Z \times_k Z)$. If the restriction of $\Phi_E$ to
$D^b_{\operatorname{coh}}(Z)$ is isomorphic to the identity functor, then $E$ is isomorphic to
$\mathbf{R}(\Delta_Z)_\ast \mathcal{O}_Z$."

**The kernel of the identity.** Let $Z$ be a proper scheme over a field $k$ and $E$ in
$D^b_{\mathrm{coh}}(Z \times_k Z)$ such that the restriction of $\Phi_E$ to $D^b_{\mathrm{coh}}(Z)$
is isomorphic to the identity functor. Then $E \cong R\Delta_*\mathcal{O}_Z$ for the diagonal
$\Delta$ of $Z$. -/
theorem lem_identity_kernel
    (θ : Nonempty ((boundedCoherentDerived Z).ι ⋙ fourierMukai b b E ≅
      (boundedCoherentDerived Z).ι)) :
    Nonempty (E ≅ derivedPushforwardStructureSheaf (pullback.diagonal b)) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CompleteIntersection (derivedPushforwardStructureSheaf)
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.10 (first isomorphism)** (`prop:inverse-kernels`).

Source statement: "In Setup 3.1, there exist isomorphisms $\mathbf{L}s^\ast E^r \star E \cong
\mathbf{R}(\Delta_{Y_1})_\ast \mathcal{O}_{Y_1}$ and $E \star \mathbf{L}s^\ast E^r \cong
\mathbf{R}(\Delta_{Y_2})_\ast \mathcal{O}_{Y_2}$."

**The inverse kernel**: the convolution $\mathbf{L}s^*E^r \star E$ is isomorphic to
$\mathbf{R}(\Delta_{Y_1})_*\mathcal{O}_{Y_1}$. -/
theorem prop_inverse_kernels_first_isomorphism :
    Nonempty (fourierMukaiConvolution f₁ f₂ f₁ E (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₁)) := by
  sorry

/-- **Proposition 3.10 (second isomorphism)** (`prop:inverse-kernels`).

Source statement: "In Setup 3.1, there exist isomorphisms $\mathbf{L}s^\ast E^r \star E \cong
\mathbf{R}(\Delta_{Y_1})_\ast \mathcal{O}_{Y_1}$ and $E \star \mathbf{L}s^\ast E^r \cong
\mathbf{R}(\Delta_{Y_2})_\ast \mathcal{O}_{Y_2}$."

**The inverse kernel**: the convolution $E \star \mathbf{L}s^*E^r$ is isomorphic to
$\mathbf{R}(\Delta_{Y_2})_*\mathcal{O}_{Y_2}$. -/
theorem prop_inverse_kernels_second_isomorphism :
    Nonempty (fourierMukaiConvolution f₂ f₁ f₂ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) E ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₂)) := by
  sorry

/-- **Proposition 3.11** (`prop:uniqueness`).

Source statement: "In Setup 3.1, let $E^\prime\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ be
such that the restrictions of $\Phi_{E^\prime}$ and $\Phi_E$ to $D^b_{\operatorname{coh}}(Y_1)$ are
isomorphic. Then $E^\prime$ is isomorphic to $E$."

**The kernel of an equivalence is unique**: a bounded complex $E'$ with coherent cohomology
whose integral transform agrees with $\Phi_E$ on the bounded complexes with coherent cohomology is
isomorphic to $E$. -/
theorem prop_uniqueness
    {E' : DerivedCategory (pullback f₁ f₂).Modules} (hE' : boundedCoherentDerived _ E')
    (h : Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E' ≅
      (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E)) : Nonempty (E' ≅ E) := by
  sorry

/-- **Proposition 3.12** (`prop:kernel-duality`).

Source statement: "In Setup 3.1, $E^\ell$ and $E^r$ are isomorphic in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$."

**The two adjoint kernels agree**: $E^\ell$ and $E^r$ are isomorphic. -/
theorem prop_kernel_duality :
    Nonempty (leftKernel f₁ f₂ E ≅ rightKernel f₁ f₂ E) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Lemma 3.13 (1, first claim)** (`lem:support`).

Source statement: "There exists an isomorphism $E \cong \mathbf{R}\mathcal{H}om(E^r, (p_2)^!
\mathcal{O}_{Y_2})$, and $\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$ as subsets of $Y_1
\times_k Y_2$."

$\mathbf{R}\mathcal{H}om(E^r, p_2^\times\mathcal{O}_{Y_2}) \cong E$ ([GL26, Lemma 8.5]). -/
theorem lem_support1_first_claim :
    have := isNoetherian_of_locallyOfFiniteType f₂
    have := isNoetherian_of_locallyOfFiniteType (pullback.snd f₁ f₂)
    Nonempty ((pullback.snd f₁ f₂).relativeDual (rightKernel f₁ f₂ E) ≅ E) := by
  sorry

/-- **Lemma 3.13 (1, second claim)** (`lem:support`).

Source statement: "There exists an isomorphism $E \cong \mathbf{R}\mathcal{H}om(E^r, (p_2)^!
\mathcal{O}_{Y_2})$, and $\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$ as subsets of $Y_1
\times_k Y_2$."

**The support of the inverse kernel**:
$\operatorname{Supp}(E^r) = \operatorname{Supp}(E)$. -/
theorem lem_support1_second_claim :
    Scheme.Modules.derivedSupp (rightKernel f₁ f₂ E) = Scheme.Modules.derivedSupp E := by
  sorry

end

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))
include hy

/-- **Lemma 3.13 (2, first factor)** (`lem:support`).

Source statement: "For every closed point $y$ of $Y_1$ (resp. $y^\prime$ of $Y_2$), there exists a
closed point $v$ of $\operatorname{Supp}(E)$ with $p_1(v) = y$ (resp. $p_2(v) = y^\prime$)."

Every closed point of $Y_1$ is the image of a closed point of $\operatorname{Supp}(E)$. -/
theorem lem_support2_first_factor :
    ∃ v ∈ Scheme.Modules.derivedSupp E, IsClosed ({v} : Set ↥(pullback f₁ f₂)) ∧
      pullback.fst f₁ f₂ v = y := by
  sorry

end

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Lemma 3.13 (2, second factor)** (`lem:support`).

Source statement: "For every closed point $y$ of $Y_1$ (resp. $y^\prime$ of $Y_2$), there exists a
closed point $v$ of $\operatorname{Supp}(E)$ with $p_1(v) = y$ (resp. $p_2(v) = y^\prime$)."

Every closed point of $Y_2$ is the image of a closed point of $\operatorname{Supp}(E)$. -/
theorem lem_support2_second_factor {y : Y₂} (hy : IsClosed ({y} : Set Y₂)) :
    ∃ v ∈ Scheme.Modules.derivedSupp E, IsClosed ({v} : Set ↥(pullback f₁ f₂)) ∧
      pullback.snd f₁ f₂ v = y := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] {z : X} (hz : IsClosed ({z} : Set X))

/-- **Lemma 3.14 (1, first claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_E(\mathbf{R}(\iota_y)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y))}) \cong \mathbf{L}(\iota_y^\prime)^\ast E$, and the
support of these objects is the closed subset $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ of
$Y_2$."

Over an algebraically closed field, the transform of the closed point $z$ is the restriction of
the kernel to the fibre over $z$:
$\Phi_E(R(\iota_z)_*\mathcal{O}_{\operatorname{Spec}(\kappa(z))}) \cong L(\iota_z')^*E$. -/
theorem lem_fibers1_first_claim (E : DerivedCategory (pullback a b).Modules) :
    Nonempty ((fourierMukai a b E).obj (CompleteIntersection.skyscraperObj X z) ≅
      (Scheme.Modules.derivedPullback (fibreInclusion a b hz)).obj E) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (1, second claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_E(\mathbf{R}(\iota_y)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y))}) \cong \mathbf{L}(\iota_y^\prime)^\ast E$, and the
support of these objects is the closed subset $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ of
$Y_2$."

The support of $\Phi_E(\mathcal{O}_y)$ is $(\iota_y')^{-1}(\operatorname{Supp}(E))$. -/
theorem lem_fibers1_second_claim :
    Scheme.Modules.derivedSupp ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y)) =
      fibreInclusion f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable [LocallyOfFiniteType f₂] {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (2, first claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_{\mathbf{L}s^\ast
E^r}(\mathbf{R}(\iota_{y^\prime})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))}) \cong
\mathbf{L}(\iota_{y^\prime}^\prime)^\ast E^r$, and the support of these objects is the closed
subset $(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ of $Y_1$."

The transform with kernel $\mathbf{L}s^*A$ of the closed point $y$ of $Y_2$ is the restriction
of $A$ to the fibre over $y$:
$\Phi_{\mathbf{L}s^*A}(\mathcal{O}_{y}) \cong \mathbf{L}(\iota_{y}')^*A$.
The kernel $E^r$ is any $A$. -/
theorem lem_fibers2_first_claim (A : DerivedCategory (pullback f₁ f₂).Modules) :
    Nonempty ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ A)).obj (skyscraperObj Y₂ y) ≅
      (Scheme.Modules.derivedPullback (fibreInclusionSnd f₁ f₂ hy)).obj A) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (2, second claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_{\mathbf{L}s^\ast
E^r}(\mathbf{R}(\iota_{y^\prime})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))}) \cong
\mathbf{L}(\iota_{y^\prime}^\prime)^\ast E^r$, and the support of these objects is the closed
subset $(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ of $Y_1$."

The support of $\Phi_{\mathbf{L}s^*E^r}(\mathcal{O}_{y})$ is
$(\iota_{y}')^{-1}(\operatorname{Supp}(E))$. -/
theorem lem_fibers2_second_claim :
    Scheme.Modules.derivedSupp ((fourierMukai f₂ f₁
        (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj (skyscraperObj Y₂ y)) =
      fibreInclusionSnd f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable [LocallyOfFiniteType f₁] {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (3, first set and the fibre)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

The preimage of $Z$ under $\iota_y'$ is homeomorphic to the fibre of $Z$ over $y$
([Stacks, Tag 01K1]). -/
theorem lem_fibers3_first_set_and_fibre (Z : Set ↥(pullback f₁ f₂)) :
    Nonempty (↥(fibreInclusion f₁ f₂ hy ⁻¹' Z) ≃ₜ ↥(Z ∩ pullback.fst f₁ f₂ ⁻¹' {y})) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (3, first set connected)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

**The fibres of the support**: $(\iota_y')^{-1}(\operatorname{Supp}(E))$ is nonempty and
connected. -/
theorem lem_fibers3_first_set_connected :
    _root_.IsConnected (fibreInclusion f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable [LocallyOfFiniteType f₂] {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (3, second set and the fibre)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

The preimage of $Z$ under $\iota_{y}'$ is homeomorphic to the fibre of $Z$ over $y$
([Stacks, Tag 01K1]). -/
theorem lem_fibers3_second_set_and_fibre (Z : Set ↥(pullback f₁ f₂)) :
    Nonempty (↥(fibreInclusionSnd f₁ f₂ hy ⁻¹' Z) ≃ₜ ↥(Z ∩ pullback.snd f₁ f₂ ⁻¹' {y})) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (3, second set connected)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

**The fibres of the support**: $(\iota_{y}')^{-1}(\operatorname{Supp}(E))$ is nonempty and
connected, for a closed point $y$ of $Y_2$. -/
theorem lem_fibers3_second_set_connected :
    _root_.IsConnected (fibreInclusionSnd f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
variable [IsAlgClosed k]

/-- **Proposition 3.15 (1, second claim)** (`prop:locus`).

Source statement: "A closed point $y$ of $Y_1$ lies in $U_1$ if, and only if,
$\Phi_E(\mathbf{R}(\iota_y)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y))})$ is isomorphic to a
shift of the skyscraper sheaf of a closed point of $Y_2$."

**The points of $U_1$**: for a closed point $y$ of $Y_1$, the fibre of
$\operatorname{Supp}(E)$ over $y$ is finite if and only if $\Phi_E(\mathcal{O}_y)$ is a shift of the
structure sheaf of a closed point of $Y_2$. -/
theorem prop_locus1_second_claim {y : Y₁} (hy : IsClosed ({y} : Set Y₁)) :
    y ∈ hE.pointLocusFst ↔ ∃ y' : Y₂, IsClosed ({y'} : Set Y₂) ∧ ∃ m : ℤ,
      Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y) ≅ (skyscraperObj Y₂ y')⟦m⟧) := by
  sorry

/-- **Proposition 3.15 (1, last claim)** (`prop:locus`).

Source statement: "Similarly, a closed point $y^\prime$ of $Y_2$ lies in $U_2$ if, and only if,
$\Phi_{\mathbf{L}s^\ast E^r}(\mathbf{R}(\iota_{y^\prime})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))})$ is isomorphic to a shift of the skyscraper
sheaf of a closed point of $Y_1$."

**The points of $U_2$**: for a closed point $y$ of $Y_2$, the fibre of
$\operatorname{Supp}(E)$ over $y$ is finite if and only if
$\Phi_{\mathbf{L}s^*E^r}(\mathcal{O}_y)$ is a shift of the structure sheaf of a closed point of
$Y_1$. -/
theorem prop_locus1_last_claim {y : Y₂} (hy : IsClosed ({y} : Set Y₂)) :
    y ∈ hE.pointLocusSnd ↔ ∃ y' : Y₁, IsClosed ({y'} : Set Y₁) ∧ ∃ m : ℤ,
      Nonempty ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj
        (skyscraperObj Y₂ y) ≅ (skyscraperObj Y₁ y')⟦m⟧) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂] [IsAlgClosed k]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE in
/-- **Proposition 3.15 (2) and (3)** (`prop:locus`).

Source statement: "Denote by $j\colon U_1 \times_k Y_2 \to Y_1 \times_k Y_2$ the base change along
$p_1$ of the inclusion of $U_1$ into $Y_1$. There exist an isomorphism $\phi\colon U_1 \to U_2$ of
schemes over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$, and a locally constant function
$\varsigma$ on $U_1$ with integer values such that $\mathbf{L}j^\ast E \cong
\mathbf{R}(\operatorname{id}_{U_1}, \phi)_\ast \mathcal{L}[\varsigma]$. Here
$(\operatorname{id}_{U_1}, \phi)\colon U_1 \to U_1 \times_k Y_2$ is the graph morphism of the
composition of $\phi$ with the inclusion of $U_2$ into $Y_2$. In fact, for every closed point $y$
of $U_1$, $\Phi_E(\mathbf{R}(\iota_y)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y))}) \cong
\mathbf{R}(\iota_{\phi(y)})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(\phi(y)))}[\varsigma(y)]$.
We have $\operatorname{Supp}(E) \cap (p_1)^{-1}(U_1) = \operatorname{Supp}(E) \cap
(p_2)^{-1}(U_2)$, and this subset of $Y_1 \times_k Y_2$ is the graph of $\phi$."

**The isomorphism $U_1 \cong U_2$.**  Let $Y_1$ and $Y_2$ be proper schemes over an
algebraically closed field $k$ and $E$ a kernel of an equivalence.  There are an isomorphism
$\phi \colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ and a locally constant
function $\varsigma$ on $U_1$ such that

* the restriction of $E$ to $U_1 \times_k Y_2$ is the direct image of $\mathcal{L}[\varsigma]$
  along the graph of $\phi$;
* $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{\phi(y)}[\varsigma(y)]$ for every closed point $y$ of
  $U_1$;
* $\operatorname{Supp}(E) \cap p_1^{-1}(U_1) = \operatorname{Supp}(E) \cap p_2^{-1}(U_2)$, and
  this set is the graph of $\phi$. -/
theorem prop_locus_two_and_three :
    ∃ (φ : hE.pointLocusFst.toScheme ≅ hE.pointLocusSnd.toScheme)
      (w : (φ.hom ≫ hE.pointLocusSnd.ι) ≫ f₂ = hE.pointLocusFst.ι ≫ f₁)
      (L : hE.pointLocusFst.toScheme.Modules)
      (s : LocallyConstant hE.pointLocusFst.toScheme ℤ),
      DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L ∧
      Nonempty ((Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj
        E ≅
        (Scheme.Modules.derivedPushforward
          (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ hE.pointLocusSnd.ι) (by simp [w]))).obj
            (Scheme.Modules.locallyConstantShift L s)) ∧
      (∀ y, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom y)))⟦s y⟧)) ∧
      Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst =
        Scheme.Modules.derivedSupp E ∩ pullback.snd f₁ f₂ ⁻¹' hE.pointLocusSnd ∧
      Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst =
        Set.range (pullback.lift hE.pointLocusFst.ι (φ.hom ≫ hE.pointLocusSnd.ι) w.symm) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels
attribute [local instance 10000]
  DCAG.Topology.hasSheafify_opens
  AlgebraicGeometry.RingedSite.moduleWEqualsLocallyBijective
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.sheafTensor_additive
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.sheafTensor_obj_additive

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Lemma 3.16** (`lem:duality`), the first object.

Source statement: "Assume Setup 3.1. There exists an isomorphism in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$: $E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast (f_1)^!
\mathcal{O}_{\operatorname{Spec}(k)} \cong E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast (f_2)^!
\mathcal{O}_{\operatorname{Spec}(k)}$."

The complex $E \otimes^{\mathbf{L}} \mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
bounded with coherent cohomology. -/
theorem lem_duality_first_object :
    boundedCoherentDerived _
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₁))) := by
  sorry

/-- **Lemma 3.16** (`lem:duality`), the isomorphism.

Source statement: "Assume Setup 3.1. There exists an isomorphism in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$: $E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast (f_1)^!
\mathcal{O}_{\operatorname{Spec}(k)} \cong E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast (f_2)^!
\mathcal{O}_{\operatorname{Spec}(k)}$."

**The kernel and the dualizing complexes**: there is an isomorphism
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)} \cong
E \otimes^{\mathbf{L}} \mathbf{L}p_2^*f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$. -/
theorem lem_duality_isomorphism :
    Nonempty (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₁)) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₂))) := by
  sorry

/-- **Lemma 3.16** (`lem:duality`), the second object.

Source statement: "Assume Setup 3.1. There exists an isomorphism in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$: $E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast (f_1)^!
\mathcal{O}_{\operatorname{Spec}(k)} \cong E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast (f_2)^!
\mathcal{O}_{\operatorname{Spec}(k)}$."

The complex $E \otimes^{\mathbf{L}} \mathbf{L}p_2^*f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
bounded with coherent cohomology. -/
theorem lem_duality_second_object :
    boundedCoherentDerived _
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₂))) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {v : ↥(pullback f₁ f₂)} (hv : v ∈ derivedSupp E)
include hE hv

/-- **Corollary 3.17 (first claim)** (`cor:gorenstein`).

Source statement: "Then $Y_1$ is Gorenstein at $p_1(v)$ if, and only if, $Y_2$ is Gorenstein at
$p_2(v)$."

**Gorenstein points.**  At a point $v$ of the support of the kernel of an equivalence, $Y_1$ is
Gorenstein at $p_1(v)$ if and only if $Y_2$ is Gorenstein at $p_2(v)$.
The point $v$ is not assumed to be closed. -/
theorem cor_gorenstein_first_claim :
    have := isNoetherian_of_locallyOfFiniteType f₁
    have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v)) ↔
      Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v)) := by
  sorry

/-- **Corollary 3.17 (last claim)** (`cor:gorenstein`).

Source statement: "In this case, the local rings $\mathcal{O}_{Y_1,p_1(v)}$ and
$\mathcal{O}_{Y_2,p_2(v)}$ have the same Krull dimension."

At a closed point $v$ of the support of the kernel of an equivalence such that $Y_1$ is
Gorenstein at $p_1(v)$, the local rings of $Y_1$ at $p_1(v)$ and of $Y_2$ at $p_2(v)$ have the same
dimension. -/
theorem cor_gorenstein_last_claim (hvc : IsClosed ({v} : Set ↥(pullback f₁ f₂)))
    (hG : have := isNoetherian_of_locallyOfFiniteType f₁
      Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v))) :
    ringKrullDim (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v)) =
      ringKrullDim (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v)) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels

/-- **Notation 3.18**.

Source statement: "Suppose that $Z$ is Gorenstein at every point of $C$. [...]
$\mathbf{L}(\iota_C)^\ast \omega_Z$ is an invertible sheaf on $C$ placed in degree zero. In this
case, [Tag 0AYR] defines the degree of $\mathbf{L}(\iota_C)^\ast \omega_Z$."

**The dualizing sheaf on a curve in the Gorenstein locus.**  Let $f \colon Z \to
\operatorname{Spec}(k)$ be a variety and $i \colon C \to Z$ a morphism whose image consists of
points at which $Z$ is Gorenstein.  Then $\mathbf{L}i^*\omega_Z$ is an invertible sheaf in degree
zero.  Its degree is `invertibleCurveDegree` (Stacks, Tag 0AYR). -/
theorem notation_3_18_dualizing_sheaf_on_curve {k : Type u} [Field k]
    {Z C : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [IsLocallyNoetherian Z] [IsIntegral Z] (i : C ⟶ Z)
    (hC : ∀ c, Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk (i c))) :
    ∃ N : C.Modules, DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N ∧
      Nonempty ((Scheme.Modules.derivedPullback i).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) := by
  sorry

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {y' : Y₂} (hy' : IsClosed ({y'} : Set Y₂))
  (hG : have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk y'))
include hE hG

/-- **Lemma 3.19 (first claim)** (`lem:degree`).

Source statement: "Then $Y_1$ is Gorenstein at every point of
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$, and $\mathbf{L}(\iota_C)^\ast
\omega_{Y_1}$ has degree zero for every curve $C$ in $Y_1$ which is contained in
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$."

**Gorenstein points on the fibres.**  If $Y_2$ is Gorenstein at the closed point $y'$, then
$Y_1$ is Gorenstein at every point of $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$. -/
theorem lem_degree_first_claim {y : Y₁}
    (hy : fibreInclusionSnd f₁ f₂ hy' y ∈ derivedSupp E) :
    have := isNoetherian_of_locallyOfFiniteType f₁
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y) := by
  sorry

end

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {y' : Y₂} (hy' : IsClosed ({y'} : Set Y₂))
  (hG : have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk y'))
variable {C : Scheme.{u}} (i : C ⟶ Y₁)

include hE hG in
/-- **Lemma 3.19 (last claim)** (`lem:degree`).

Source statement: "Then $Y_1$ is Gorenstein at every point of
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$, and $\mathbf{L}(\iota_C)^\ast
\omega_{Y_1}$ has degree zero for every curve $C$ in $Y_1$ which is contained in
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$."

**The degree of the dualizing sheaf on the fibres.**  Let $Y_1$ be a variety and $Y_2$ be
Gorenstein at the closed point $y'$.  Then $\mathbf{L}(\iota_C)^*\omega_{Y_1}$ has degree zero for
every curve $C$ in $Y_1$ which is contained in $(\iota_{y'}')^{-1}(\operatorname{Supp}(E))$. -/
theorem lem_degree_last_claim [IsIntegral Y₁] [IsClosedImmersion i]
    [IsCurve k (i ≫ f₁)] (hC : ∀ c, fibreInclusionSnd f₁ f₂ hy' (i c) ∈ derivedSupp E)
    (N : C.Modules)
    [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (e : (Scheme.Modules.derivedPullback i).obj
      ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
      (DerivedCategory.singleFunctor C.Modules 0).obj N) :
    invertibleCurveDegree k (i ≫ f₁)
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N = 0 := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.20** (`prop:curves`).

Source statement: "Assume Setup 3.1 where $k$ is algebraically closed and $Y_1$ is a variety. Let
$y$ be a closed point of the Gorenstein locus of $Y_1$ such that $\mathbf{L}(\iota_C)^\ast
\omega_{Y_1}$ has nonzero degree for every curve $C$ in $Y_1$ which contains $y$ and is contained
in the Gorenstein locus of $Y_1$. Then $y$ lies in the open subset $U_1$ of Proposition 3.15."

**Points on which every curve has nonzero degree.**  Let $Y_1$ be a variety and $y$ a closed
point of its Gorenstein locus such that $\mathbf{L}(\iota_C)^*\omega_{Y_1}$ has nonzero degree for
every curve $C$ in $Y_1$ which contains $y$ and is contained in the Gorenstein locus.  Then $y$ lies
in $U_1$.  The pullback $\mathbf{L}(\iota_C)^*\omega_{Y_1}$ is an invertible sheaf $N$ in degree
zero by `exists_isInvertible_dualizingSheaf_iso_of_isGorenstein`, and the hypothesis is on the
degree of $N$. -/
theorem prop_curves [IsIntegral Y₁] {y : Y₁}
    (hy : IsClosed ({y} : Set Y₁)) (hG : have := isNoetherian_of_locallyOfFiniteType f₁
      Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y))
    (h : have := isNoetherian_of_locallyOfFiniteType f₁
      ∀ (C : Scheme.{u}) (i : C ⟶ Y₁) [IsClosedImmersion i] [IsCurve k (i ≫ f₁)],
      y ∈ Set.range i → (∀ c, Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (i c))) →
      ∀ (N : C.Modules)
        [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N],
      Nonempty ((Scheme.Modules.derivedPullback i).obj
          ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) →
      invertibleCurveDegree k (i ≫ f₁)
        (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N ≠ 0) :
    y ∈ hE.pointLocusFst := by
  sorry

end

end

/-! ## Normality (Section 4) -/

section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

section

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- **Notation 4.1** (`not:differentials`), the transcendence degree: for an integral scheme locally
of finite type over a field `k`, of dimension `d`, the transcendence degree of the function field
over `k` is `d` [Stacks, Tag 0A21]. -/
theorem not_differentials_transcendence_degree [IsIntegral Z] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Algebra.trdeg k Z.functionField = d := by
  sorry

/-- **Notation 4.1** (`not:differentials`), the dimensions: for an integral scheme `Z` locally of
finite type over a perfect field `k`, of dimension `d`, the vector space `Ω_{k(Z)/k}` has dimension
`d`, and `Ω^d_{k(Z)/k}` has dimension one. -/
theorem not_differentials_dimensions [PerfectField k] [IsIntegral Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Module.Finite Z.functionField Ω[Z.functionField⁄k] ∧
      Module.finrank Z.functionField Ω[Z.functionField⁄k] = d ∧
      Module.finrank Z.functionField (⋀[Z.functionField]^d Ω[Z.functionField⁄k]) = 1 := by
  sorry

end

/-- **Lemma 4.3** (`lem:regular-forms`).

Source statement: "Let $k$ be an algebraically closed field, $Z$ a variety over $k$ of Krull
dimension $d$, and $z$ a regular point of $Z$. Then the $\mathcal{O}_{Z,z}$-module
$\Omega^d_{\mathcal{O}_{Z,z}/k}$ is free of rank one, and the inclusion of $\mathcal{O}_{Z,z}$ into
$k(Z)$ induces an injective map from $\Omega^d_{\mathcal{O}_{Z,z}/k}$ to $\Omega^d_{k(Z)/k}$. Its
image depends only on the subring $\mathcal{O}_{Z,z}$ of $k(Z)$."

Here `k` is perfect, and `Z` is an integral scheme locally of finite type over `k`.  The last
conjunct says that every `k`-algebra `A` with the same image in `k(Z)` as `𝒪_{Z,z}` has the same
forms. -/
theorem lem_regular_forms
    (k : Type u) [Field k] [PerfectField k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z)
    [IsRegularLocalRing (Z.presheaf.stalk z)] :
    letI := algebraStalkOfField k f z
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    haveI := isScalarTower_algebraStalkOfField k f z
    Module.Free (Z.presheaf.stalk z) (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) ∧
      Module.finrank (Z.presheaf.stalk z) (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) = 1 ∧
      Function.Injective
        (KaehlerDifferential.mapExteriorPower k (Z.presheaf.stalk z) Z.functionField d) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra A Z.functionField]
        [IsScalarTower k A Z.functionField],
        Set.range (algebraMap A Z.functionField) =
          Set.range (algebraMap (Z.presheaf.stalk z) Z.functionField) →
        (KaehlerDifferential.integralForms k A Z.functionField d :
            Set (⋀[Z.functionField]^d Ω[Z.functionField⁄k])) =
          KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d := by
  sorry

end

section

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open AlgebraicGeometry AlgebraicGeometry.Scheme

section

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] (d : ℕ)

/-- **Lemma 4.5 (1)** (`lem:canonical-sheaf1`), the stalks.

Source statement: "For every regular point $z$ of $Z$ (e.g. a point of codimension at most one), the
stalk of $\mathcal{M}$ at $z$ is $\Omega^d_{\mathcal{O}_{Z,z}/k}$."

Here `ℳ` is `canonicalForms`, the field `k` is perfect, and `Z` is a normal integral scheme locally
of finite type over `k`.  The stalk at `z` of a subsheaf of the constant sheaf `Ω^d_{k(Z)/k}`
consists of the elements that are sections of the subsheaf over some neighbourhood of `z`. -/
theorem lem_canonical_sheaf1_stalks (k : Type u) [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z] [LocallyOfFiniteType f]
    {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z) [IsRegularLocalRing (Z.presheaf.stalk z)] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI (z : Z) : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
    haveI (z : Z) := isScalarTower_algebraStalkOfField k f z
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ U : Z.Opens, z ∈ U ∧ genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U)) ↔
        β ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d := by
  sorry

/-- **Lemma 4.5 (1)** (`lem:canonical-sheaf1`), the sections over the regular locus.

Source statement: "More precisely, on the regular locus of $Z$, $\mathcal{M}$ is the image of
$\Omega^d_{Z/k}$ under the map to the constant sheaf $\Omega^d_{k(Z)/k}$ which sends a section to
its germ at the generic point of $Z$."

Here the image is computed on sections: over every nonempty open subset `U` consisting of regular
points, the sections of `ℳ` are exactly the germs of the sections of `Ω^d_{Z/k}` over `U`.  The map
is injective over `U` (`injective_formGerm`), so its image is a sheaf. -/
theorem lem_canonical_sheaf1_image (k : Type u) [Field k]
    [PerfectField k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (U : Z.Opens) [Nonempty U]
    (hU : ∀ z ∈ U, IsRegularLocalRing (Z.presheaf.stalk z)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) ↔
        ∃ s : Γ(f.relativeDifferentialForms (d : ℤ), U), formGerm k f d U s = β := by
  sorry

end

end

section

open CategoryTheory AlgebraicGeometry

/-- **Lemma 4.5 (1), the points of codimension at most one** (`lem:canonical-sheaf`).

Source statement: "For every regular point $z$ of $Z$ (e.g.\ a point of codimension at most
one)".

The points of codimension at most one of a locally Noetherian normal scheme are regular. -/
theorem lem_canonical_sheaf1_points_of_small_codimension {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] {z : Z} (hz : Order.coheight z ≤ 1) :
    IsRegularLocalRing (Z.presheaf.stalk z) := by
  sorry

end

section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
  [IsProper f] {d : ℕ}

/-- **Lemma 4.5 (2)** (`lem:canonical-sheaf2`).

Source statement: "There exists an injective $\mathcal{O}_Z$-linear map
$\omega_Z \to \Omega^d_{k(Z)/k}$ with image $\mathcal{M}$."

Here `Z` is a normal proper variety of dimension `d` over a perfect field, and `ℳ` is the subsheaf
of canonical forms. -/
theorem lem_canonical_sheaf2 [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∃ φ : dualizingSheaf f ⟶ genericSheaf Z (⋀[Z.functionField]^d Ω[Z.functionField⁄k]),
      ∀ U : Z.Opens, Function.Injective (φ.app U) ∧
        ∀ s, s ∈ Set.range (φ.app U) ↔ s ∈ (canonicalForms k f d).obj (op U) := by
  sorry

/-- **Notation 4.6** (`not:canonical-sheaf`): a fixed isomorphism from the dualizing sheaf of a
normal proper variety `Z` of dimension `d` to the subsheaf of canonical forms of the constant sheaf
`Ω^d_{k(Z)/k}`. -/
theorem not_canonical_sheaf [PerfectField k] [IsNormal Z] (hd : topologicalKrullDim Z = d) :
    Nonempty (dualizingSheaf f ≅ genericSubsheaf (canonicalForms k f d)) := by
  sorry

/-- **Notation 4.6** (`not:canonical-sheaf`), the stalks: for a point `z` of a normal proper variety
`Z` of dimension `d`, the stalk `ω_{Z,z}` is a submodule of the stalk of `ω_Z` at the generic point,
that is, the map between them is injective. -/
theorem not_canonical_sheaf_stalks [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) (z : Z) :
    Function.Injective
      ((dualizingSheaf f).presheaf.stalkSpecializes (genericPoint_specializes z)) := by
  sorry

end

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
  [IsProper f] {d : ℕ}
variable {Z' : Scheme.{u}} [IsIntegral Z'] (g : Z' ⟶ Z) [IsProper g] [IsDominant g]

/-- **Notation 4.6** (`not:canonical-sheaf`), the pushforward as a module: for a proper birational
morphism `g : Z' ⟶ Z` from a normal variety to a proper variety of dimension `d`, the pushforward of
`ω_{Z'}` is isomorphic to the subsheaf `pushforwardCanonicalForms` of the constant sheaf
`Ω^d_{k(Z)/k}`, by pullback of forms and the fixed isomorphism for `Z'`. -/
theorem not_canonical_sheaf_pushforward_as_module [PerfectField k] [IsNormal Z'] (hg : IsBirational
    g)
    (hd : topologicalKrullDim Z = d) :
    Nonempty ((Scheme.Modules.pushforward g).obj (dualizingSheaf (g ≫ f)) ≅
      genericSubsheaf (pushforwardCanonicalForms k f g d)) := by
  sorry

end

end

section

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open AlgebraicGeometry AlgebraicGeometry.Scheme

section

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)
variable [IsIntegral Z] [IsIntegral Z']
variable (d : ℕ)

/-- **Lemma 4.7 (1)** (`lem:pushforward1`).

Source statement: "For every point `z` of codimension one of `Z`, there exists a point `z'` of
codimension one of `Z'` with `g(z') = z` and `𝒪_{Z',z'} = 𝒪_{Z,z}` as subrings of `k(Z)`."

Here `Z` and `Z'` are integral schemes, `Z` is normal and locally Noetherian, and the equality is
one of subrings of `k(Z')`, with which `k(Z)` is identified by `g`. -/
theorem lem_pushforward1 [IsNormal Z] [IsLocallyNoetherian Z] [IsProper g]
    [IsDominant g] (hg : IsBirational g) (z : Z) (hz : Order.coheight z = 1) :
    ∃ y : Z', Order.coheight y = 1 ∧ g y = z ∧
      (algebraMap (Z'.presheaf.stalk y) Z'.functionField).range =
        (g.functionFieldMap.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField)).range := by
  sorry

/-- **Lemma 4.7 (2)** (`lem:pushforward2`).

Source statement: "We have `g_* ω_{Z'} ⊆ ω_Z`."

Here `ω_Z` is `canonicalForms`, as in Notation 4.6, for `Z` normal and locally of finite type over
an arbitrary field, and the inclusion of subsheaves is stated on the sections over every open
subset. -/
theorem lem_pushforward2 [IsNormal Z] [LocallyOfFiniteType f] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    ∀ U, (pushforwardCanonicalForms k f g d).obj U ≤ (canonicalForms k f d).obj U := by
  sorry

/-- **Lemma 4.7 (3)** (`lem:pushforward3`).

Source statement: "We have $g_* \omega_{Z'} = \omega_Z$ if, and only if,
$\omega_{Z,g(z')} \subseteq \Omega^d_{\mathcal{O}_{Z',z'}/k}$ for every point $z'$ of codimension
one of $Z'$."

An element of the stalk `ω_{Z,z}` is a form that is a section of `ω_Z` over a neighbourhood of
`z`. -/
theorem lem_pushforward3 [IsNormal Z] [LocallyOfFiniteType f] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI (y : Z') : Algebra k (Z'.presheaf.stalk y) := algebraStalkOfField k (g ≫ f) y
    haveI (y : Z') := isScalarTower_algebraStalkOfField k (g ≫ f) y
    pushforwardCanonicalForms k f g d = canonicalForms k f d ↔
      ∀ y : Z', Order.coheight y = 1 →
        ∀ (U : Z.Opens) (β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k]),
        g y ∈ U → genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) →
          pullbackForms k f g d β ∈
            KaehlerDifferential.integralForms k (Z'.presheaf.stalk y) Z'.functionField d := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace AlgebraicGeometry.Scheme.Modules
    DCAG.DerivedTensor.RingedSite
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Lemma 4.11** (`lem:partner`), (1), the first two claims: **a partner of a Cohen–Macaulay
variety.**  If $Y_1$ is integral and Cohen–Macaulay of dimension $d$, then $Y_2$ is connected,
Cohen–Macaulay and equidimensional of dimension $d$, and
$f_i^!\mathcal{O}_{\operatorname{Spec}(k)} \cong \omega_{Y_i}[d]$ for $i = 1, 2$.

Source statement: "The scheme $Y_2$ is connected, Cohen--Macaulay, and equidimensional of Krull
dimension $d$. Moreover, there exist isomorphisms
$(f_1)^! \mathcal{O}_{\operatorname{Spec}(k)} \cong \omega_{Y_1}[d]$ and
$(f_2)^! \mathcal{O}_{\operatorname{Spec}(k)} \cong \omega_{Y_2}[d]$".

Here $k$ is an arbitrary field, and $Y_1$ need not be normal. -/
theorem lem_partner1_partner [AlgebraicGeometry.IsIntegral Y₁]
    (hE : IsPartnerKernel f₁ f₂ E) (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) {d : ℕ}
    (hd : topologicalKrullDim Y₁ = d) :
    ConnectedSpace Y₂ ∧ AlgebraicGeometry.IsCohenMacaulay Y₂ ∧ Equidimensional Y₂ ∧
      topologicalKrullDim Y₂ = d ∧
      Nonempty (dualizingComplex f₁ ≅
        ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))⟦(d : ℤ)⟧) ∧
      Nonempty (dualizingComplex f₂ ≅
        ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂))⟦(d : ℤ)⟧) := by
  sorry

/-- **Lemma 4.11** (`lem:partner`), (1), the last claim: the two twists of the kernel by the
dualizing sheaves are bounded with coherent cohomology.

Source statement: "… in $D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$." -/
theorem lem_partner1_category_of_twists (hE : IsPartnerKernel f₁ f₂ E) :
    boundedCoherentDerived (pullback f₁ f₂)
        (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)))) ∧
      boundedCoherentDerived (pullback f₁ f₂)
        (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) := by
  sorry

/-- **Lemma 4.11** (`lem:partner`), (1), the last claim: **the twists of the kernel by the
dualizing sheaves.**  If $Y_1$ is Cohen–Macaulay and equidimensional, then
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\omega_{Y_1} \cong
E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\omega_{Y_2}$.

Source statement: "… and an isomorphism
$\theta\colon E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast \omega_{Y_1} \to
E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast \omega_{Y_2}$ in
$D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$."

Both sides are bounded with coherent cohomology by
`boundedCoherentDerived_tensor_dualizingSheaf`. -/
theorem lem_partner1_twists (hE : IsPartnerKernel f₁ f₂ E)
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd : Equidimensional Y₁) :
    Nonempty (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
    AlgebraicGeometry.Scheme.Modules DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂] in
/-- **Lemma 4.11** (`lem:partner`), (2): **the generic point of the graph.**  Let $\xi$ be the
generic point of $U$ and suppose that $Y_1$ is integral.  The function $\varsigma$ is constant,
$i(\xi)$ is the generic point of $Y_1$, the closure of $\phi(\xi)$ is that of the image of $\phi$
and an irreducible component of $Y_2$, and $i$ and $\phi$ induce isomorphisms of the local rings at
$i(\xi)$ and $\phi(\xi)$ with that of $U$ at $\xi$.

Source statement: "The function $\varsigma$ is constant with value $m$, and $S$ is the closure of
$U_2$ in $Y_2$. In particular, $S$ is an irreducible component of $Y_2$. Moreover, $\phi$ induces an
isomorphism from $\mathcal{O}_{Y_2,\xi_2}$ to $k(Y_1) = \mathcal{O}_{Y_1,\xi_1}$."

The source has for $U$ the open subset $U_1$ of Proposition 3.15.  Here $U$ is an integral scheme
with open immersions $i$ to $Y_1$ and $\phi$ to $Y_2$. -/
theorem lem_partner2 [AlgebraicGeometry.IsIntegral Y₁] (i : U ⟶ Y₁) (φ : U ⟶ Y₂)
    [IsOpenImmersion i] [IsOpenImmersion φ] (s : LocallyConstant U ℤ) :
    (∀ z, s z = s (genericPoint U)) ∧ i (genericPoint U) = genericPoint Y₁ ∧
      closure {φ (genericPoint U)} = closure (Set.range φ) ∧
      closure {φ (genericPoint U)} ∈ irreducibleComponents Y₂ ∧
      IsIso (i.stalkMap (genericPoint U)) ∧ IsIso (φ.stalkMap (genericPoint U)) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)
variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

omit [IsOpenImmersion φ] in
/-- **Lemma 4.11** (`lem:partner`), (3): if the local ring of $U$ at $u$ is a field, the first
projection identifies the local ring of $Y_1$ at the image of $\gamma(u)$ with the residue field of
$\gamma(u)$.

Source statement: "Moreover, $p_1$ induces an isomorphism from $k(Y_1)$ to the residue field
$\kappa(v_0)$, and $p_2$ induces an isomorphism from $\mathcal{O}_{Y_2,\xi_2}$ to $\kappa(v_0)$." -/
theorem lem_partner3_first_residue_field_map (hu : IsField (U.presheaf.stalk u)) :
    Function.Bijective ((IsLocalRing.residue ((pullback f₁ f₂).presheaf.stalk (graphMap w u))).comp
      ((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom) := by
  sorry

/-- **Lemma 4.11** (`lem:partner`), (3): if the local ring of $U$ at $u$ is a field, the
isomorphisms from the local rings of $Y_1$ and $Y_2$ to that of $U$ are compatible with the maps to
the residue field of $\gamma(u)$.

Source statement: "Furthermore, the isomorphism of (2), followed by the first of these isomorphisms,
is the second." -/
theorem lem_partner3_compatibility (hu : IsField (U.presheaf.stalk u)) (c) :
    IsLocalRing.residue _ (((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom
        ((graphStalkEquivSnd w u).symm (graphStalkEquivFst w u c))) =
      IsLocalRing.residue _ (((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom c) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
    AlgebraicGeometry.Scheme.Modules DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₁] [IsOpenImmersion φ] in
/-- **Lemma 4.11** (`lem:partner`), (3), the last claim: **the stalk of the kernel at the generic
point of the graph** is $\kappa(v_0)[\varsigma(\xi)]$.

Source statement: "In fact, $E_{v_0} \cong \kappa(v_0)[m]$ in
$D(\mathcal{O}_{Y_1 \times_k Y_2,v_0})$."

The isomorphism `e` is that of Proposition 3.15 (2). -/
theorem lem_partner3_stalk_of_kernel
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) :
    Nonempty ((derivedStalkFunctor (graphMap w (genericPoint U))).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of ((pullback f₁ f₂).presheaf.stalk (graphMap w (genericPoint U)))
          (IsLocalRing.ResidueField ((pullback f₁ f₂).presheaf.stalk
            (graphMap w (genericPoint U))))))⟦s (genericPoint U)⟧) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

/-- **Lemma 4.11** (`lem:partner`), (3): the first projection of $\gamma(u)$ is $i(u)$.

Source statement: "We have $p_1(v_0) = \xi_1$ and $p_2(v_0) = \xi_2$."

Here $u$ is any point of $U$; the generic point of $U$ gives the first equation, since $i$ maps it
to the generic point of $Y_1$. -/
theorem lem_partner3_first_projection (u : U) : pullback.fst f₁ f₂ (graphMap w u) = i u := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)
variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

/-- **Lemma 4.11** (`lem:partner`), (3): if the local ring of $U$ at $u$ is a field, the second
projection identifies the local ring of $Y_2$ at the image of $\gamma(u)$ with the residue field of
$\gamma(u)$.

Source statement: "Moreover, $p_1$ induces an isomorphism from $k(Y_1)$ to the residue field
$\kappa(v_0)$, and $p_2$ induces an isomorphism from $\mathcal{O}_{Y_2,\xi_2}$ to $\kappa(v_0)$." -/
theorem lem_partner3_second_residue_field_map (hu : IsField (U.presheaf.stalk u)) :
    Function.Bijective ((IsLocalRing.residue ((pullback f₁ f₂).presheaf.stalk (graphMap w u))).comp
      ((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

/-- **Lemma 4.11** (`lem:partner`), (3): the second projection of $\gamma(u)$ is $\phi(u)$.

Source statement: "We have $p_1(v_0) = \xi_1$ and $p_2(v_0) = \xi_2$."

Here $u$ is any point of $U$; the generic point of $U$ gives the second equation. -/
theorem lem_partner3_second_projection (u : U) : pullback.snd f₁ f₂ (graphMap w u) = φ u := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
    AlgebraicGeometry.Scheme.Modules DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₂] [IsOpenImmersion φ] in
/-- **Lemma 4.11** (`lem:partner`), (4), the first claim for $Y_1$: the stalk of $\omega_{Y_1}$ at
the first projection of $v_0$ is free of rank one.

Source statement: "Then $\omega_{Y_1,\xi_1}$ and $\omega_{Y_2,\xi_2}$ are $k(Y_1)$-vector spaces of
dimension one."

The first projection of $v_0$ is $\xi_1$ by `fst_graphMap_apply`. -/
theorem lem_partner4_dimension_for_first_factor
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁) :
    Nonempty (Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))
      ≃ₗ[Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))]
        (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₁)) := by
  sorry

/-- **Lemma 4.11** (`lem:partner`), (4), the source and the target of the comparison: the products
identify $H^{-m}(E_{v_0}) \otimes \omega_{Y_i,\xi_i}$ with $H^{-m}$ of the stalk at $v_0$ of
$E \otimes^{\mathbf{L}} \mathbf{L}p_i^*\omega_{Y_i}$, for $i = 1, 2$.

Source statement: "… as a map
$H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_1,\xi_1} \to
H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_2,\xi_2}$."

The tensor products are over the local rings at $\xi_1$ and $\xi_2$, which are both identified
with $k(Y_1)$. -/
theorem lem_partner4_tensor_products
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) :
    Function.Bijective ((pullback.fst f₁ f₂).tensorStalkProduct (graphMap w (genericPoint U)) E
        (dualizingSheaf f₁) (-s (genericPoint U))) ∧
      Function.Bijective ((pullback.snd f₁ f₂).tensorStalkProduct (graphMap w (genericPoint U)) E
        (dualizingSheaf f₂) (-s (genericPoint U))) := by
  sorry

/-- **Lemma 4.11** (`lem:partner`), (4), the last claim: **the stalks of the dualizing sheaves at
the generic point of a graph.**

Source statement: "… and there exists a unique $k(Y_1)$-linear isomorphism
$\psi\colon \omega_{Y_1,\xi_1} \to \omega_{Y_2,\xi_2}$ such that $H^{-m}(\theta_{v_0})$ is the
tensor product of the identity of $H^{-m}(E_{v_0})$ with $\psi$, as a map
$H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_1,\xi_1} \to
H^{-m}(E_{v_0}) \otimes_{k(Y_1)} \omega_{Y_2,\xi_2}$."

The first condition says that $\psi$ is linear along the identification of the local rings at
$\xi_1$ and $\xi_2$.  The second says that $H^{-m}(\theta_{v_0})$ maps the product of $a$ and $x$ to
that of $a$ and $\psi(x)$; by `bijective_tensorStalkProduct_dualizingSheaf` these products generate
the source and the target and identify them with the printed tensor products. -/
theorem lem_partner4_comparison
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s))
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :
    ∃! ψ : (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₁) ≃+
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₂),
      (∀ c x, ψ (c • x) = (graphStalkEquivSnd w (genericPoint U)).symm
        (graphStalkEquivFst w (genericPoint U) c) • ψ x) ∧
      ∀ a x, (DerivedCategory.homologyFunctor _ (-s (genericPoint U) + 0)).map
          ((derivedStalkFunctor (graphMap w (genericPoint U))).map θ.hom)
            ((pullback.fst f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E
              (dualizingSheaf f₁) (-s (genericPoint U)) a x) =
        (pullback.snd f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E
          (dualizingSheaf f₂) (-s (genericPoint U)) a (ψ x) := by
  sorry

/-- **Lemma 4.11** (`lem:partner`), (4), the second claim: the source and the target of the stalk at
$v_0$ of an isomorphism of the twists of $E$ by the dualizing sheaves have cohomology only in degree
$-\varsigma(\xi)$.

Source statement: "Moreover, for every isomorphism $\theta$ as in (1), the source and the target of
its stalk $\theta_{v_0}$ at $v_0$ have cohomology only in degree $-m$". -/
theorem lem_partner4_degrees
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) {n :
        ℤ}
    (hn : n ≠ -s (genericPoint U)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedStalkFunctor (graphMap w (genericPoint U))).obj
          (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
            ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
              ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)))))) ∧
      IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedStalkFunctor (graphMap w (genericPoint U))).obj
          (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
            ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
              ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))))) := by
  sorry

omit [AlgebraicGeometry.IsProper f₁] [IsOpenImmersion i] in
/-- **Lemma 4.11** (`lem:partner`), (4), the first claim for $Y_2$: the stalk of $\omega_{Y_2}$ at
the second projection of $v_0$ is free of rank one.

Source statement: "Then $\omega_{Y_1,\xi_1}$ and $\omega_{Y_2,\xi_2}$ are $k(Y_1)$-vector spaces of
dimension one."

The second projection of $v_0$ is $\xi_2$ by `snd_graphMap_apply`. -/
theorem lem_partner4_dimension_for_second_factor
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂) :
    Nonempty (Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))
      ≃ₗ[Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))]
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₂)) := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace AlgebraicGeometry.Scheme.Modules
    DCAG.DerivedTensor.RingedSite
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U]
  [AlgebraicGeometry.IsIntegral Y₁] {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

/-- **Lemma 4.13** (`lem:dvr`).

Source statement: "[...] let $R$ be a discrete valuation ring with fraction field $k(Y_1)$. Suppose
$g\colon \operatorname{Spec}(R) \to Y_1 \times_k Y_2$ is a morphism which maps the generic point of
$\operatorname{Spec}(R)$ to $v_0$ and induces the identity of $\kappa(v_0) = k(Y_1)$ on the residue
fields at these points. Denote by $y \in Y_1$ and $y^\prime \in Y_2$ the images of the closed point
of $\operatorname{Spec}(R)$ under $p_1 \circ g$ and $p_2 \circ g$. Then $y^\prime$ lies in $S$, and
$\psi (R \cdot \omega_{Y_1,y}) = R \cdot \omega_{Y_2,y^\prime}^\sharp$."

The condition on $g$ is `hg`: its restriction to $\operatorname{Spec} k(Y_1)$ is the generic point
of the graph. That $y^\prime$ lies in $S$ says that $\phi(\xi)$ is a generalization of $y^\prime$,
and the equality is stated after applying $\psi^{-1}$, in the stalk of $\omega_{Y_1}$ at the generic
point, which is a module over $R$ through $k(Y_1)$. By Lemma 4.11, $Y_2$ is Cohen--Macaulay and
equidimensional; the proof does not use this. -/
theorem lem_dvr (hE : boundedCoherentDerived (pullback f₁ f₂) E)
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s))
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂))))
    {ψ} (hψ : IsInducedStalkEquiv w θ (-s (genericPoint U)) ψ)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R Y₁.functionField]
    [IsFractionRing R Y₁.functionField] {g : Spec (.of R) ⟶ pullback f₁ f₂}
    (hg : Spec.map (CommRingCat.ofHom (algebraMap R Y₁.functionField)) ≫ g = genericGraphPoint w)
    {y₁ : Y₁} (hy₁ : pullback.fst f₁ f₂ (g (IsLocalRing.closedPoint R)) = y₁)
    {y₂ : Y₂} (hy₂ : pullback.snd f₁ f₂ (g (IsLocalRing.closedPoint R)) = y₂) :
    letI : Module R ((dualizingSheaf f₁).presheaf.stalk (genericPoint Y₁)) :=
      .compHom _ (algebraMap R (Y₁.presheaf.stalk (genericPoint Y₁)))
    ∃ h : φ (genericPoint U) ⤳ y₂,
      Submodule.span R (ψ.symm '' (dualizingSheaf f₂).stalkImage h) =
        Submodule.span R
          ((dualizingSheaf f₁).stalkImage (genericPoint_specializes y₁) : Set _) := by
  sorry

end

end

section

open CategoryTheory
attribute [local instance] HasDerivedCategory.standard
open Dualizing
universe v w

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {ω : Type u} [AddCommGroup ω] [Module R ω] {n : ℤ}
  {K : Type v} [Field K] [Algebra R K]
  {W : Type w} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- **Lemma 4.14 (1)** (`lem:conductor`).

Source statement: "Let $R$ be a Cohen--Macaulay Noetherian local ring of Krull dimension one and
$\omega$ a finite $R$-module such that $\omega[1]$ is a dualizing complex of $R$. Fix a minimal
prime ideal $\mathfrak{p}$ of $R$ such that $R_{\mathfrak{p}}$ is a field, i.e. $R_{\mathfrak{p}}$
is the fraction field of $R/\mathfrak{p}$. Denote by $R^\nu$ the integral closure of
$R/\mathfrak{p}$ in $R_{\mathfrak{p}}$ and $\omega^\sharp$ the image of $\omega$ in the
$R_{\mathfrak{p}}$-vector space $\omega_{\mathfrak{p}}$. Let
$\operatorname{ev}\colon \operatorname{Hom}_R(R^\nu,\omega) \to \omega_{\mathfrak{p}}$ be the map
which sends a homomorphism $h$ to the image of $h(1)$ in $\omega_{\mathfrak{p}}$. Then the following
hold: (1) The map $\operatorname{ev}$ is injective. Its image is an $R^\nu$-submodule of
$\omega_{\mathfrak{p}}$ which is contained in $\omega^\sharp$."

Here `ω` may be in any degree; that `R` is Cohen–Macaulay and `ω` finite follows.  `K` and `W` are
any models of `R_𝔭` and `ω_𝔭`, and the integral closures of `R` and of `R/𝔭` in `K` are equal.  The
prime `𝔭` is minimal because its local ring `K` is a field. -/
theorem lem_conductor1 (hR : ringKrullDim R = 1)
    (hω : IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω)))
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime K p] (l : ω →ₗ[R] W)
    [IsLocalizedModule p.primeCompl l] :
    Function.Injective (integralClosure.evalOne K l) ∧
      (∀ (c : integralClosure R K), ∀ y ∈ LinearMap.range (integralClosure.evalOne K l),
        (c : K) • y ∈ LinearMap.range (integralClosure.evalOne K l)) ∧
      LinearMap.range (integralClosure.evalOne K l) ≤ LinearMap.range l := by
  sorry

/-- **Lemma 4.14 (2)** (`lem:conductor`).

Source statement: "If the image of $\operatorname{ev}$ is equal to the $R^\nu$-submodule of
$\omega_{\mathfrak{p}}$ generated by $\omega^\sharp$, then $R$ is a discrete valuation ring." -/
theorem lem_conductor2 (hR : ringKrullDim R = 1)
    (hω : IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω)))
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime K p] (l : ω →ₗ[R] W)
    [IsLocalizedModule p.primeCompl l]
    (h : (LinearMap.range (integralClosure.evalOne K l) : Set W) =
      Submodule.span (integralClosure R K) (LinearMap.range l : Set W)) :
    ∃ _ : IsDomain R, IsDiscreteValuationRing R := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry.Scheme
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsProper f]
variable {S' : Scheme.{u}} [IsIntegral S'] (π : S' ⟶ Z) [IsFinite π]

/-- **Lemma 4.15** (`lem:component`).  Let `Z` be a proper Cohen--Macaulay scheme over a perfect
field `k`, equidimensional of dimension `d`, and `π : S' ⟶ Z` a finite morphism from a normal
integral scheme which is an isomorphism on local rings at the generic point of `S'`, with image `ξ`.
There is an isomorphism `γ` from `ω_{Z,ξ}` to the `d`-forms of the function field of `S'`, linear
over it, such that

1. the forms of `𝒪_{S',z'}` are contained in the `𝒪_{S',z'}`-module generated by the image under `γ`
   of the image of `ω_{Z,π z'}` in `ω_{Z,ξ}`, for every point `z'` of codimension one of `S'`;
2. if, for a point `z` of codimension one of `Z` in the closure of `ξ`, equality holds at all points
   `z'` with `π z' = z`, then `𝒪_{Z,z}` is a discrete valuation ring.

Source statement: "Let $k$ be an algebraically closed field. Suppose $Z$ is a proper scheme over $k$
which is Cohen--Macaulay and equidimensional of Krull dimension $d$. Fix an irreducible component
$S$ of $Z$ with generic point $\xi$ such that $\mathcal{O}_{Z,\xi}$ is a field. [...] Then there
exists a $k(S)$-linear isomorphism $\gamma\colon \omega_{Z,\xi} \to \Omega^d_{k(S)/k}$ with the
following properties: (1) [...] If $z'$ has codimension one and $z := \pi(z')$, then
$\Omega^d_{\mathcal{O}_{S^\nu,z'}/k} \subseteq \mathcal{O}_{S^\nu,z'} \cdot
\gamma(\omega_{Z,z}^\sharp)$. (2) Let $z$ be a point of $S$ of codimension one in $Z$. If
equality holds in (1) for all points $z'$ of $S^\nu$ with $\pi(z') = z$, then $\mathcal{O}_{Z,z}$ is
a discrete valuation ring."

The printed case is that of the normalization `S' = S^ν` of `S`:
`exists_stalk_dualizingSheaf_equiv_forms_normalization`. -/
theorem lem_component [PerfectField k] [IsNormal S']
    [IsIso (π.stalkMap (genericPoint S'))] (hZ : AlgebraicGeometry.IsCohenMacaulay Z)
    (he : Equidimensional Z) {d : ℕ} (hd : topologicalKrullDim Z = d) :
    letI : Algebra k S'.functionField := algebraStalkOfField k (π ≫ f) (genericPoint S')
    letI (z' : S') : Algebra k (S'.presheaf.stalk z') := algebraStalkOfField k (π ≫ f) z'
    haveI (z' : S') := isScalarTower_algebraStalkOfField k (π ≫ f) z'
    have h (z' : S') : π (genericPoint S') ⤳ π z' := (genericPoint_specializes z').map π.continuous
    ∃ γ : (dualizingSheaf f).presheaf.stalk (π (genericPoint S')) ≃+
        ⋀[S'.functionField]^d Ω[S'.functionField⁄k],
      (∀ (r : Z.presheaf.stalk (π (genericPoint S'))) (w), γ (r • w) =
        (show S'.functionField from π.stalkMap (genericPoint S') r) • γ w) ∧
      (∀ z' : S', ringKrullDim (S'.presheaf.stalk z') = 1 →
        KaehlerDifferential.integralForms k (S'.presheaf.stalk z') S'.functionField d ≤
          Submodule.span (S'.presheaf.stalk z')
            (γ '' (dualizingSheaf f).stalkImage (h z'))) ∧
      ∀ z : Z, π (genericPoint S') ⤳ z → ringKrullDim (Z.presheaf.stalk z) = 1 →
        (∀ z' : S', π z' = z →
          KaehlerDifferential.integralForms k (S'.presheaf.stalk z') S'.functionField d =
            Submodule.span (S'.presheaf.stalk z')
              (γ '' (dualizingSheaf f).stalkImage (h z'))) →
        ∃ _ : IsDomain (Z.presheaf.stalk z), IsDiscreteValuationRing (Z.presheaf.stalk z) := by
  sorry

include f in
/-- **Lemma 4.15 (1)** (`lem:component`), first sentence.  Let `Z` be proper over a field and
equidimensional, and `π : S' ⟶ Z` a finite morphism from an integral scheme which is an isomorphism
on local rings at the generic point.  A point `z'` of `S'` has codimension one if and only if `π z'`
has codimension one in `Z`.

Source statement: "A point $z'$ of $S^\nu$ has codimension one if, and only if, $\pi(z')$ has
codimension one in $Z$."

The printed case is that of the normalization `S' = S^ν` of an irreducible component `S` of `Z`
whose generic point has a field as local ring in `Z`. -/
theorem lem_component1_first_sentence [IsIso (π.stalkMap (genericPoint S'))]
    (hd : Equidimensional Z) (z' : S') :
    ringKrullDim (S'.presheaf.stalk z') = 1 ↔ ringKrullDim (Z.presheaf.stalk (π z')) = 1 := by
  sorry

end

end

section

open Set AlgebraicGeometry

section

variable {Z : Scheme.{u}}

/-- **Lemma 4.16** (`lem:connected`).

Source statement: "Let $S$ be an irreducible component of a connected Noetherian scheme $Z$ which
satisfies Serre's condition $(S_2)$. Assume that no point $z$ of $S$ such that $\mathcal{O}_{Z,z}$
has Krull dimension at most one lies on another irreducible component of $Z$. Then $Z = S$ as sets."
-/
theorem lem_connected [IsNoetherian Z] [ConnectedSpace Z]
    (hZ : HasPropertySk Z 2) {S : Set Z} (hS : S ∈ irreducibleComponents Z)
    (h : ∀ z ∈ S, ringKrullDim (Z.presheaf.stalk z) ≤ 1 →
      ∀ T ∈ irreducibleComponents Z, z ∈ T → T = S) :
    S = univ := by
  sorry

end

end

section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Theorem 4.17** (`thm:normal-precise`).

Source statement: "Assume Setup 3.1 where $k$ is algebraically closed, $Y_1$ is a normal variety
with pseudo-rational singularities, and the open subset $U_1$ of Proposition 3.15 is nonempty. Then
$Y_2$ is a normal variety, and the open subset $U_2$ of Proposition 3.15 is dense in $Y_2$."

The number $d$ is the dimension of $Y_1$, on which the definition of pseudo-rational singularities
depends. -/
theorem thm_normal_precise [IsAlgClosed k] [IsProper f₁] [IsProper f₂]
    (hE : IsPartnerKernel f₁ f₂ E)
    [IsVariety k f₁] [IsNormal Y₁] {d : ℕ} (hd : topologicalKrullDim Y₁ = d)
    (h : HasPseudoRationalSingularities k f₁ d) (hU : (hE.pointLocusFst : Set Y₁).Nonempty) :
    IsVariety k f₂ ∧ IsNormal Y₂ ∧ Dense (hE.pointLocusSnd : Set Y₂) := by
  sorry

end

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

/-- **Proposition 4.18** (`prop:not-normal`).

Source statement: "Let $k$ be an algebraically closed field whose characteristic is neither two nor
three. Then there exist integral projective schemes $Y_1$ and $Y_2$ over $k$ of Krull dimension two
which are Fourier–Mukai partners such that $Y_1$ is normal and $Y_2$ is not normal. In fact, $Y_1$
and $Y_2$ can be chosen to be local complete intersections which are Fourier–Mukai partners given by
a kernel for which the open subset $U_1$ of Proposition 3.15 is nonempty."

**A normal and a non-normal partner.** Projective means that there is a closed immersion into some
$\mathbf{P}^n_k$. The scheme $U_1$ is the open subscheme of the points of $Y_1$ over which the
support of the kernel has finite fibre (`DCAG.FieldKernels.IsPartnerKernel.pointLocusFst`).
-/
theorem prop_not_normal (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    ∃ (Y₁ Y₂ : Scheme.{u}) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k))
      (_ : IsProper f₁) (_ : IsProper f₂) (E : DerivedCategory (pullback f₁ f₂).Modules)
      (hE : IsPartnerKernel f₁ f₂ E),
      (IsVariety k f₁ ∧ AlgebraicGeometry.IsProjectiveMorphism f₁ ∧ topologicalKrullDim Y₁ = 2 ∧
        Scheme.IsLocalCompleteIntersectionOver k f₁) ∧
      (IsVariety k f₂ ∧ AlgebraicGeometry.IsProjectiveMorphism f₂ ∧ topologicalKrullDim Y₂ = 2 ∧
        Scheme.IsLocalCompleteIntersectionOver k f₂) ∧
      IsNormal Y₁ ∧ ¬ IsNormal Y₂ ∧ (hE.pointLocusFst : Set Y₁).Nonempty := by
  sorry

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.HProjective
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

/-- **Remark 4.19** (`rem:not-normal`).

Source statement: "By Proposition 4.18, the hypothesis on pseudo-rational singularities in
Theorem 4.17 cannot be replaced by the condition that $Y_1$ is Cohen--Macaulay, or even a local
complete intersection."

The surfaces of Proposition 4.18 satisfy the other hypotheses of Theorem 4.17, and $Y_1$ is a local
complete intersection, hence Cohen--Macaulay, but $Y_2$ is not normal.  Therefore $Y_1$ does not
have pseudo-rational singularities. -/
theorem rem_not_normal (k : Type u) [Field k]
    [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    ∃ (Y₁ Y₂ : Scheme.{u}) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) (_ : IsProper f₁)
      (_ : IsProper f₂) (_ : IsVariety k f₁) (E : DerivedCategory (pullback f₁ f₂).Modules)
      (hE : IsPartnerKernel f₁ f₂ E),
      AlgebraicGeometry.IsProjectiveMorphism f₁ ∧ topologicalKrullDim Y₁ = 2 ∧
      IsNormal Y₁ ∧ Scheme.IsLocalCompleteIntersectionOver k f₁ ∧ IsCohenMacaulay Y₁ ∧
      (hE.pointLocusFst : Set Y₁).Nonempty ∧ ¬ IsNormal Y₂ ∧
      ¬ Scheme.HasPseudoRationalSingularities k f₁ 2 := by
  sorry

end

/-! ## Toric varieties (Section 5) -/

section

open Module PointedCone
open scoped TensorProduct
open DCAG.Toric

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]
  {σ F : PointedCone K (K ⊗[ℤ] Dual ℤ M)}

/-- **Definition 5.3 (ray generators)**.

Source statement: "the points of $\operatorname{X}_\ast(T)$ on a ray of $\sigma$ form a semigroup
with a unique generator $w$."

**Every ray of a rational cone has exactly one ray generator** [CLS11, p. 29]. A face `F` of
dimension one of a strongly convex rational cone is the ray through a lattice point `w` which
generates the semigroup of the lattice points on `F`, and `w` is unique. -/
theorem definition_5_3_generator_of_ray (hσ : IsRationalCone σ) (hF : F.IsFaceOf σ)
    (h : finrank K (Submodule.span K (F : Set (K ⊗[ℤ] Dual ℤ M))) = 1) :
    ∃! w : Dual ℤ M, IsRayGenerator σ w ∧ hull K {(1 : K) ⊗ₜ[ℤ] w} = F := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct
open DCAG.Toric

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {Z : Over (Spec (.of k))}

/-- **Notation 5.4**, the fan of a toric variety.

Source statement: "[...] there exist a fan and, for every cone $\sigma$ of this fan, an affine open
subscheme $U_\sigma$ of $Z$ such that the subschemes $U_\sigma$ cover $Z$ and contain $T$. Moreover,
there exist isomorphisms $U_\sigma \cong \operatorname{Spec}(k[\sigma^\vee \cap
\operatorname{X}^\ast(T)])$ under which the inclusion of $T = \operatorname{Spec}(k[
\operatorname{X}^\ast(T)])$ into $U_\sigma$ is induced by the inclusion of $k[\sigma^\vee \cap
\operatorname{X}^\ast(T)]$ into $k[\operatorname{X}^\ast(T)]$."

Let `Z` be a normal toric variety over an algebraically closed
field for a torus `T` that is isomorphic to the spectrum of $k[M]$ for a lattice `M`.  There are a
fan and, for every cone `σ` of it, an affine open subscheme $U_σ$ that is stable under `T` and
contains `T`, such that the $U_σ$ cover `Z` and $U_σ ∩ U_τ = U_{σ ∩ τ}$.  Moreover, $U_σ$ is the
image of an open immersion of $\mathrm{Spec}\,k[σ^∨ ∩ M]$ whose restriction to the torus is the
inclusion of `T`.  The print cites the statement; the stability and the intersections are stated in
addition, and the dimension of `Z` may be zero. -/
theorem notation_5_4_fan_of_toric_variety [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]
    {T : Over (Spec (.of k))} [GrpObj T] [ModObj T Z] (e : splitTorus k M ≅ T) [IsMonHom e.hom]
    (i : T ⟶ Z) [IsToricVariety i] :
    ∃ (Δ : Set (PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M))) (U : Δ → Z.left.Opens), IsFan Δ ∧
      (∀ σ, IsAffineOpen (U σ) ∧ IsStable T (U σ) ∧ i.left.opensRange ≤ U σ) ∧
      (∀ z, ∃ σ, z ∈ U σ) ∧
      (∀ σ τ ρ : Δ, ρ.1 = σ.1 ⊓ τ.1 → U ρ = U σ ⊓ U τ) ∧
      ∀ σ : Δ, ∃ j : Spec (.of (monoidSubalgebra k (dualMonoid σ.1))) ⟶ Z.left,
        ∃ _ : IsOpenImmersion j, j.opensRange = U σ ∧
        Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ.1)).val.toRingHom) ≫ j =
          e.hom.left ≫ i.left := by
  sorry

end

end

section

open Module PointedCone
open scoped TensorProduct
open DCAG.Toric

section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]
variable {σ : PointedCone K (K ⊗[ℤ] Dual ℤ M)}
variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **Lemma 5.5** (`lem:dual-cones`), the first claim: there is a lattice point in the interior of
the dual cone of a rational cone `σ`.

Source statement: "Let $k$ be an algebraically closed field, $T$ a torus over $k$, and $\sigma$ a
cone. Then $\operatorname{X}^\ast(T)^+_\sigma$ is nonempty."

Here `M` is the character lattice $\operatorname{X}^\ast(T)$, and `σ` is a cone over an arbitrary
archimedean ordered field, such as `ℝ`. -/
theorem lem_dual_cones_first_claim [Archimedean K] (hσ : IsRationalCone σ) :
    (positiveCharacters σ).Nonempty := by
  sorry

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma 5.5** (`lem:dual-cones`), the second claim: if `u` lies in the interior of the dual
cone, then every element of `M` lies in $σ^∨ ∩ M$ after the addition of a multiple of `u`.

Source statement: "Moreover, for all $u \in \operatorname{X}^\ast(T)^+_\sigma$ and
$u^\prime \in \operatorname{X}^\ast(T)$ there exists an integer $b \geq 0$ such that
$u^\prime + b u \in \sigma^\vee \cap \operatorname{X}^\ast(T)$." -/
theorem lem_dual_cones_second_claim (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ positiveCharacters σ) (u' : M) : ∃ b : ℕ, u' + b • u ∈ dualMonoid σ := by
  sorry

/-- **Lemma 5.5** (`lem:dual-cones`), the last claim: for a rational cone `σ` the monoid
$σ^∨ ∩ M$ generates the group `M`.

Source statement: "In particular, $\sigma^\vee \cap \operatorname{X}^\ast(T)$ generates the group
$\operatorname{X}^\ast(T)$." -/
theorem lem_dual_cones_last_claim [Archimedean K] (hσ : IsRationalCone σ) :
    AddSubgroup.closure (dualMonoid σ : Set M) = ⊤ := by
  sorry

end

end

section

open Module AddMonoidAlgebra KaehlerDifferential
open scoped TensorProduct
open DCAG.Toric

section

variable {k K : Type u} [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
  [Algebra k K] [IsScalarTower k k[M] K] [IsFractionRing k[M] K] {d : ℕ}
  [Module.Free ℤ M] [Module.Finite ℤ M] {F : Type*} [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)}

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- **Lemma 5.6** (`lem:toric-dvr`): the forms $χ^u β$ for the `u` in the interior of the dual
cone are forms of every discrete valuation ring of `K` which contains the ring of $σ^∨ ∩ M$.

Source statement: "Let $k$ be an algebraically closed field, $T$ a torus of Krull dimension $d$ over
$k$, $\sigma$ a cone, and $R$ the local ring at a point of a variety over $k$ with function field
$k(T)$. If $R$ is a discrete valuation ring and
$k[\sigma^\vee \cap \operatorname{X}^\ast(T)] \subseteq R$, then
$\chi^u \beta_T \in \Omega^d_{R/k}$ for every $u \in \operatorname{X}^\ast(T)^+_\sigma$."

Here `k` is an arbitrary field, and `R` is any discrete valuation ring over `k` with fraction field
`K`.  The module `integralForms k R K d` is the image of $\Omega^d_{R/k}$ in $\Omega^d_{K/k}$. -/
theorem lem_toric_dvr (hσ : IsRationalCone σ)
    (b : Basis (Fin d) ℤ M) (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    (hR : ∀ v ∈ dualMonoid σ, (character k K v : K) ∈ Set.range (algebraMap R K)) {u : M}
    (hu : u ∈ positiveCharacters σ) :
    (character k K u : K) • torusForm k K b ∈ integralForms k R K d := by
  sorry

end

end

section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential
open DCAG.Toric
attribute [local instance 10000] AddMonoidAlgebra.instNontrivial EuclideanDomain.toNontrivial

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z : Scheme.{u}} [IsIntegral Z] (f : Z ⟶ Spec (.of k))
  (i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z) [IsOpenImmersion i]
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)} (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)
  {d : ℕ} (b : Basis (Fin d) ℤ M)
include hi hσ hj

/-- **Lemma 5.7** (`lem:toric-differentials`), the first claim: the canonical forms on the open
subscheme $U_σ$ of a toric variety are the `k`-linear span of the forms $χ^u β$ for the `u` in `M`
with $⟨u, w⟩ ≥ 1$ for all ray generators `w` of `σ`.

Source statement: "Let $k$ be an algebraically closed field, $Z$ a proper toric variety over $k$
with torus $T$ of Krull dimension $d$, and $\sigma$ a cone of the fan of $Z$. We may identify
$\omega_Z$ with a subsheaf of the constant sheaf $\Omega^d_{k(T)/k}$ on $Z$ [...]. Then
$\omega_Z(U_\sigma)$ is the $k$-linear span of the forms $\chi^u \beta_T$ with $u \in
\operatorname{X}^\ast(T)^+_\sigma$."

Here `k` is an arbitrary field, and `Z` is an integral scheme over `k` with a chart `i` of the torus
and a chart `j` of the cone that agree on the torus.  The subsheaf is `Scheme.canonicalForms`, which
for `Z` normal and proper over a perfect field `k` is the dualizing sheaf
(`FieldKernels.nonempty_dualizingSheaf_iso_canonicalForms`). -/
theorem lem_toric_differentials_sections :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      Scheme.genericSection Z _ j.opensRange ω ∈
          (Scheme.canonicalForms k f d).obj (op j.opensRange) ↔
        ω ∈ Submodule.span k ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ) := by
  sorry

/-- **Lemma 5.7** (`lem:toric-differentials`), the second claim: the forms $χ^u β$ for the `u` in
`M` with $⟨u, w⟩ ≥ 1$ for all ray generators `w` of `σ` generate the module of the canonical forms
at every point `z` of $U_σ$ over the local ring at `z`.

Source statement: "Moreover, for every point $z$ of $U_\sigma$, these forms generate the
$\mathcal{O}_{Z,z}$-submodule $\omega_{Z,z}$ of $\Omega^d_{k(T)/k}$."

The left side says that the form lies in the stalk at `z`: it is a section over a neighbourhood
of `z`. -/
theorem lem_toric_differentials_stalks [IsLocallyNoetherian Z] {z : Z}
    (hz : z ∈ j.opensRange) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    letI : Algebra (AddMonoidAlgebra k M) Z.functionField := i.toFunctionField.toAlgebra
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ W : Z.Opens, z ∈ W ∧
        Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W)) ↔
      ω ∈ Submodule.span (Z.presheaf.stalk z)
        ((fun u ↦ (character k Z.functionField u : Z.functionField) •
          torusForm k Z.functionField b) '' positiveCharacters σ) := by
  sorry

end

end

section

open Module AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct KaehlerDifferential
open DCAG.Toric

section

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z Z' : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] (f : Z ⟶ Spec (.of k))
  {i : Spec (.of (AddMonoidAlgebra k M)) ⟶ Z} [IsOpenImmersion i]
  (hi : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
  {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F]
  {σ : PointedCone F (F ⊗[ℤ] Dual ℤ M)} (hσ : IsRationalCone σ)
  (j : Spec (.of (monoidSubalgebra k (dualMonoid σ))) ⟶ Z) [IsOpenImmersion j]
  (hj : Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ)).val.toRingHom) ≫ j = i)
  (d : ℕ) (hd : finrank ℤ M = d)
  [IsIntegral Z'] [IsNormal Z'] [IsLocallyNoetherian Z'] (g : Z' ⟶ Z) [IsDominant g]

/-- **Lemma 5.8** (`lem:toric-pseudo-rational`): **toric varieties have pseudo-rational
singularities.**  A normal toric variety `Z` of dimension `d` over an algebraically closed field is
Cohen-Macaulay, and for every proper birational morphism `g : Z' ⟶ Z` from a normal integral scheme
the canonical forms of `Z` are the pushforward of those of `Z'`.

Source statement: "Let $k$ be an algebraically closed field and $Z$ a proper toric variety over $k$.
Then $Z$ has pseudo-rational singularities."

Here `Z` need not be proper. -/
theorem lem_toric_pseudo_rational {k : Type u} [Field k] [IsAlgClosed k]
    {T Z : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T Z] (i : T ⟶ Z)
    [IsToricVariety i] {d : ℕ} (hd : topologicalKrullDim Z.left = d) :
    Scheme.HasPseudoRationalSingularities k Z.hom d := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DCAG.FieldKernels
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.Toric

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Proposition 5.9** (`prop:torus`): **the torus lies in the locus of finite fibres.**  If $Y_1$
is a proper toric variety over an algebraically closed field with torus $T$ and $E$ is the kernel of
an equivalence with a proper scheme, then the support of $E$ has finite fibres over the points of
$T$.

Source statement: "Assume Setup 3.1 where $k$ is algebraically closed and $Y_1$ is a toric variety
with torus $T$. Then $T$ is contained in the open subset $U_1$ of Proposition 3.15."

Here $U_1$ is `hE.pointLocusFst`, and $T$ is the image of the open immersion `i`. -/
theorem prop_torus (hE : IsPartnerKernel f₁ f₂ E) {T : Over (Spec (.of k))}
    [GrpObj T] [IsSplitTorus k T] [ModObj T (Over.mk f₁)] (i : T ⟶ Over.mk f₁)
    [h : IsToricVariety i] : i.left.opensRange ≤ hE.pointLocusFst := by
  sorry

end

end

section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
    DCAG.Toric

section

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

/-- **Definition 5.11 (stable)**.

Source statement: "An open subscheme $U$ of $Z_1$ is stable under $G$ if $\mu_1$ maps $G \times_k U$
into $U$."

An open subscheme is stable if and only if the action maps `T × W` into `W`. -/
theorem definition_5_11_stable {W : Z.left.Opens} :
    IsStable T W ↔ (snd T Z).left ⁻¹ᵁ W ≤ (ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W := by
  sorry

/-- **Definition 5.11 (equivariant)**.

Source statement: "A morphism $g\colon U \to Z_2$ over $k$ from such an open subscheme is
equivariant if $g \circ \mu_1|_{G \times_k U} = \mu_2 \circ (\operatorname{pr}_1, g \circ
\operatorname{pr}_2)$ as morphisms from $G \times_k U$ to $Z_2$."

A morphism from a stable open subscheme is equivariant for the restricted action if and only if it
commutes with the actions. -/
theorem definition_5_11_equivariant {Y : Over (Spec (.of k))} [ModObj T Y] {W : Z.left.Opens}
    (h : IsStable T W) (g : overOpen W ⟶ Y) :
    (letI := h.modObj; IsModHom T g) ↔ h.smul ≫ g = T ◁ g ≫ ModObj.smul (M := T) (X := Y) := by
  sorry

end

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    DCAG.CategoricalPreliminaries AlgebraicGeometry.Scheme.Modules DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]
variable [AlgebraicGeometry.IsNoetherian Y₁]
  [AlgebraicGeometry.IsNoetherian Y₂]
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Notation 5.12 (equivalence)** (`not:group`).

Source statement: "$\Theta_\lambda$ is an equivalence."

The functor $\Theta_\lambda$ is an equivalence on the bounded complexes with coherent
cohomology. -/
theorem not_group_equivalence (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    IsEquivalenceOn (boundedCoherentDerived Y₂) (boundedCoherentDerived Y₂)
      (translationTransform f₁ f₂ E l) := by
  sorry

/-- **Notation 5.12 (unit)** (`not:group`).

Source statement: "$\Theta_{1_G}$ is isomorphic to the identity functor."

$\Theta_1$ is the identity on the bounded complexes with coherent cohomology. -/
theorem not_group_unit :
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        translationTransform f₁ f₂ E (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) ≅
      (boundedCoherentDerived Y₂).ι) := by
  sorry

/-- **Notation 5.12 (products)** (`not:group`).

Source statement: "$\Theta_{\lambda \lambda^\prime} \cong \Theta_\lambda \circ
\Theta_{\lambda^\prime}$ for closed points $\lambda$ and $\lambda^\prime$ of $G$."

$\Theta_{\lambda\lambda'} \cong \Theta_\lambda \circ \Theta_{\lambda'}$ on the bounded complexes
with coherent cohomology. -/
theorem not_group_products (l l' : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E (l * l') ≅
      (boundedCoherentDerived Y₂).ι ⋙ translationTransform f₁ f₂ E l' ⋙
        translationTransform f₁ f₂ E l) := by
  sorry

end

end

section

open CategoryTheory MonoidalCategory AlgebraicGeometry

/-- **Notation 5.12 (the group)** (`not:group`).

Source statement: "$G$ is a variety."

A connected smooth quasi-compact group scheme over a field is a variety: it is reduced by
[Stacks, 056T], irreducible by [Stacks, 0B7Q] and separated by [Stacks, 047L]. -/
theorem not_group_group {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [Smooth G.hom] [QuasiCompact G.hom] [ConnectedSpace G.left] : IsVariety k G.hom := by
  sorry

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over DCAG.CompleteIntersection
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k]
variable {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
  (E : DerivedCategory (pullback f₁ f₂).Modules)
  [IsNoetherian Y₁] [IsNoetherian Y₂] [IsNoetherian (pullback f₁ f₂)]
  (G : Over (Spec (.of k))) [GrpObj G] [ModObj G (Over.mk f₁)]

/-- **Lemma 5.13** (`lem:family-of-kernels`).

Source statement: "there exists $A\in D^b_{\operatorname{coh}}(G \times_k Y_2 \times_k Y_2)$ such
that $\mathbf{L}(\iota_{(\lambda,y^\prime)}^\prime)^\ast A \cong
\Theta_\lambda(\mathbf{R}(\iota_{y^\prime})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))})$ for all closed points $\lambda$ of $G$ and
$y^\prime$ of $Y_2$."

**The transforms of points form a family.** There is a bounded complex $A$ with coherent
cohomology on $(G \times_k Y_2) \times_k Y_2$ whose restriction to the fibre over every rational
point $(\lambda, y)$ of $G \times_k Y_2$ is $\Theta_\lambda(\mathcal{O}_y)$. -/
theorem lem_family_of_kernels [IsAlgClosed k] [Smooth G.hom]
    [QuasiCompact G.hom] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ A : DerivedCategory (pullback (G ⊗ Over.mk f₂).hom f₂).Modules,
      boundedCoherentDerived _ A ∧
      ∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((Scheme.Modules.derivedPullback (pointInclusion (lift l y) f₂)).obj A ≅
          (translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y))) := by
  sorry

end

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Over DCAG.Toric
    DCAG.CompleteIntersection DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
  {G : Over (Spec (.of k))} [GrpObj G] [ModObj G (Over.mk f₁)]
variable [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]

/-- **Proposition 5.14** (`prop:action`).

Source statement: "there exists an action $\mu_2\colon G \times_k Y_2 \to Y_2$ of $G$ on $Y_2$ such
that $\Theta_\lambda(\mathbf{R}(\iota_{y^\prime})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))}) \cong
\mathbf{R}(\iota_{\mu_2(\lambda,y^\prime)})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(\mu_2(\lambda,y^\prime)))}$ for all closed points $\lambda$
of $G$ and $y^\prime$ of $Y_2$. Moreover, the open subsets $U_1$ and $U_2$ are stable under $G$, and
$\phi\colon U_1 \to U_2$ is equivariant for the actions of $G$."

**The action on a Fourier–Mukai partner and the locus of points.** Let $Y_1$ and $Y_2$ be proper
schemes over an algebraically closed field which are Fourier–Mukai partners given by $E$, with $Y_2$
reduced, and let a smooth connected group scheme $G$ of finite type act on $Y_1$. There is an action
of $G$ on $Y_2$ with $\Theta_\lambda(\mathcal{O}_y) \cong \mathcal{O}_{\lambda y}$ for all points
$\lambda$ of $G$ and $y$ of $Y_2$. The open subschemes $U_1$ and $U_2$ are stable under $G$, and
every morphism $\phi \colon U_1 \to U_2$ over $k$ with $\Phi_E(\mathcal{O}_y) \cong
\mathcal{O}_{\phi(y)}[m]$ for some $m$ at each point $y$ of $U_1$ is equivariant; the isomorphism of
Proposition 3.15 is such a morphism.  The closed points $y$ are given as the morphisms
$\operatorname{Spec} k \to Y$ over $k$. -/
theorem prop_action [IsAlgClosed k] [Smooth G.hom] [QuasiCompact G.hom]
    [ConnectedSpace G.left] [IsReduced Y₂] (hE : IsPartnerKernel f₁ f₂ E) :
    ∃ _ : ModObj G (Over.mk f₂),
      (∀ (l : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk f₂),
        Nonempty ((translationTransform f₁ f₂ E l).obj (skyscraperObj Y₂ (imagePoint y)) ≅
          skyscraperObj Y₂ (imagePoint (y ≫ ModObj.translate (Over.mk f₂) l)))) ∧
      ∃ (h₁ : IsStable (Z := Over.mk f₁) G hE.pointLocusFst)
        (h₂ : IsStable (Z := Over.mk f₂) G hE.pointLocusSnd),
        letI := h₁.modObj
        letI := h₂.modObj
        ∀ φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶
            overOpen (Z := Over.mk f₂) hE.pointLocusSnd,
          (∀ y, ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj
              (skyscraperObj Y₁ (imagePoint (y ≫ overOpenι (Z := Over.mk f₁) _))) ≅
            (skyscraperObj Y₂ (imagePoint (y ≫ φ ≫ overOpenι (Z := Over.mk f₂) _)))⟦m⟧)) →
          IsModHom G φ := by
  sorry

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
variable {T : Over (Spec (.of k))} [GrpObj T] [IsSplitTorus k T] [ModObj T (Over.mk f₁)]
  (i : T ⟶ Over.mk f₁) [IsToricVariety i]

/-- **Theorem 5.15** (`thm:toric-precise`).

Source statement: "Let $\phi\colon U_1 \to U_2$ be the isomorphism of Proposition 3.15. Then there
exists an action of $T$ on $Y_2$ with the following properties: (1) With this action, $Y_2$ is a
toric variety with torus $T$. (2) We have $T \subseteq U_1$. Moreover, $U_1 \subseteq Y_1$ and $U_2
\subseteq Y_2$ are dense and stable under $T$. (3) The isomorphism $\phi$ is equivariant for the
actions of $T$. (4) For every closed point $y$ of $U_1$, $\Phi_E$ maps the skyscraper sheaf of $y$
to a shift of the skyscraper sheaf of $\phi(y)$."

The isomorphism `φ` is the one of Proposition 3.15, which (4) determines. -/
theorem thm_toric_precise :
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (_ : ModObj T (Over.mk f₂))
      (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
      (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd)
      (hT : Set.range i.left ⊆ (hE.pointLocusFst : Set Y₁)),
      IsToricVariety (liftOverOpen i hE.pointLocusFst hT ≫ φ.hom ≫
        overOpenι (Z := Over.mk f₂) hE.pointLocusSnd) ∧
      Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
      (letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom) ∧
      ∀ y : hE.pointLocusFst.toScheme, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        ∃ m : ℤ, Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom.left y)))⟦m⟧) := by
  sorry

end

end

section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Functor
    DCAG.Toric

section

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- **Remark 5.17 (covering)** (`rem:base-change`).

Source statement: "the projection from $Z \times_k \operatorname{Spec}(\overline{k})$ to $Z$ is
flat, affine, and surjective. Hence, [...] it is an fpqc covering."

The projection from the base change to $K$ is an fpqc covering. That it is flat, affine and
surjective are instances of Mathlib. -/
theorem rem_base_change_covering (X : Over (Spec (.of k))) :
    Presieve.singleton (fieldExtensionProj K X) ∈ Scheme.fpqcPrecoverage X.left := by
  sorry

/-- **Remark 5.17 (morphisms)** (`rem:base-change`).

Source statement: "a morphism over $k$ is determined by its base change to $\overline{k}$."

A morphism over $k$ is determined by its base change to $K$. -/
theorem rem_base_change_morphisms :
    (fieldExtension (k := k) K).Faithful := by
  sorry

/-- **Remark 5.17 (isomorphisms)** (`rem:base-change`).

Source statement: "a morphism over $k$ whose base change to $\overline{k}$ is an isomorphism is an
isomorphism."

A morphism over $k$ is an isomorphism if its base change to $K$ is. -/
theorem rem_base_change_isomorphisms {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    [h : IsIso ((fieldExtension K).map f)] : IsIso f := by
  sorry

end

end

section

open CategoryTheory Limits AlgebraicGeometry DCAG.FieldKernels

section

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}
  (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- **Remark 5.17 (fiber products)** (`rem:base-change`).

Source statement: "Base change is compatible with compositions and with fiber products over $k$."

The scheme $(Z \times_k \operatorname{Spec}(k')) \times_{k'}
(Y \times_k \operatorname{Spec}(k'))$, with its projection to $Z \times_k Y$, is the base change of
$Z \times_k Y$ to an extension field $k'$. -/
theorem rem_base_change_fiber_products :
    IsPullback (productBaseChangeProj k' a b)
      (pullback.fst _ _ ≫ pullback.snd a (fieldExtensionMap k k')) (pullback.fst a b ≫ a)
      (fieldExtensionMap k k') := by
  sorry

end

end

section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
    AlgebraicGeometry.Space
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000]
  DCAG.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- **Lemma 5.18** (`lem:closure`).

Source statement: "Let $k$ be a field.  Choose an extension field $k^\prime$ of $k$.  Suppose $Y_1$
and $Y_2$ are proper schemes over $k$ which are Fourier--Mukai partners given by
$E\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$.  Denote by
$t^\prime\colon (Y_1 \times_k Y_2) \times_k \operatorname{Spec}(k^\prime) \to Y_1 \times_k Y_2$ the
projection.  Then $Y_1 \times_k \operatorname{Spec}(k^\prime)$ and
$Y_2 \times_k \operatorname{Spec}(k^\prime)$ are proper schemes over $k^\prime$ which are
Fourier--Mukai partners given by $\mathbf{L}(t^\prime)^\ast E$."

The source of `t'` is written as the fibre product of `Y₁ ×ₖ Spec k'` and `Y₂ ×ₖ Spec k'` over `k'`,
and `t'` is `productBaseChangeProj`. -/
theorem lem_closure {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂]
    (E : DerivedCategory (pullback f₁ f₂).Modules) (hE : IsPartnerKernel f₁ f₂ E) :
    IsProper (pullback.snd f₁ (fieldExtensionMap k k')) ∧
      IsProper (pullback.snd f₂ (fieldExtensionMap k k')) ∧
      IsPartnerKernel (pullback.snd f₁ (fieldExtensionMap k k'))
        (pullback.snd f₂ (fieldExtensionMap k k'))
        ((Scheme.Modules.derivedPullback (productBaseChangeProj k' f₁ f₂)).obj E) := by
  sorry

end

end

section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DCAG.Toric
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}

/-- **Lemma 5.19** (`lem:descent-graph`).

Source statement: "Let $k$ be a field, $\overline{k}$ an algebraic closure of $k$, $Z$ a scheme of
finite presentation over $k$, $Y$ a separated scheme of finite presentation over $k$, and
$E\in D^b_{\operatorname{coh}}(Z \times_k Y)$.  Denote by
$t^\prime\colon (Z \times_k Y) \times_k \operatorname{Spec}(\overline{k}) \to Z \times_k Y$ the
projection.  Assume that there exist a morphism
$g^\prime\colon Z \times_k \operatorname{Spec}(\overline{k}) \to
Y \times_k \operatorname{Spec}(\overline{k})$ over $\overline{k}$, an invertible sheaf
$\mathcal{L}^\prime$ on $Z \times_k \operatorname{Spec}(\overline{k})$, and an integer $m$ such that
$\mathbf{L}(t^\prime)^\ast E \cong
\mathbf{R}(\operatorname{id}, g^\prime)_\ast \mathcal{L}^\prime[m]$.
Here $(\operatorname{id}, g^\prime)$ is the graph morphism of $g^\prime$ with target
$(Z \times_k Y) \times_k \operatorname{Spec}(\overline{k})$.  Then there exist a morphism
$g\colon Z \to Y$ over $k$ whose base change to $\overline{k}$ is $g^\prime$ and an invertible sheaf
$\mathcal{L}$ on $Z$ such that
$E \cong \mathbf{R}(\operatorname{id}_Z, g)_\ast \mathcal{L}[m]$."

The extension $k'$ of $k$ is arbitrary, $Z$ is any scheme over $k$, and $Y$ is quasi-compact and
separated over $k$. -/
theorem lem_descent_graph (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
    [QuasiCompact b] [IsSeparated b] (E : DerivedCategory (pullback a b).Modules)
    (hE : boundedCoherentDerived _ E)
    (g' : pullback a (fieldExtensionMap k k') ⟶ pullback b (fieldExtensionMap k k'))
    (w' : g' ≫ pullback.snd b (fieldExtensionMap k k') = pullback.snd a (fieldExtensionMap k k'))
    (L' : (pullback a (fieldExtensionMap k k')).Modules)
    (hL' : DCAG.SheafOfModules.IsInvertible
      (pullback a (fieldExtensionMap k k')).presheaf
      (pullback a (fieldExtensionMap k k')).ringCatSheaf.property L') (m : ℤ)
    (e : Nonempty ((Scheme.Modules.derivedPullback (productBaseChangeProj k' a b)).obj E ≅
      (derivedPushforwardModules (pullback.lift (𝟙 _) g' (by rw [Category.id_comp, w']))).obj
        ((inDegreeZero L')⟦m⟧))) :
    ∃ (g : Z ⟶ Y) (w : g ≫ b = a) (L : Z.Modules),
      ((fieldExtension k').map (Over.homMk g w : Over.mk a ⟶ Over.mk b)).left = g' ∧
      DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property L ∧
      Nonempty (E ≅ (derivedPushforwardModules
        (pullback.lift (f := a) (g := b) (𝟙 Z) g (by rw [Category.id_comp, w]))).obj
          ((inDegreeZero L)⟦m⟧)) := by
  sorry

end

end

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules DCAG.Toric DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [IsProper f₁] [IsProper f₂] {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Theorem 5.20 (1), first claim** (`thm:arithmetic-toric-precise`).

Source statement: "The scheme $Y_2$ is an arithmetic toric variety."

If $E$ is a kernel that makes $Y_1$ and $Y_2$ Fourier–Mukai partners and $Y_1$ is an arithmetic
toric variety, then so is $Y_2$. -/
theorem thm_arithmetic_toric_precise1_first_claim (hE : IsPartnerKernel f₁ f₂ E)
    (h : IsArithmeticToric K (Over.mk f₁)) : IsArithmeticToric K (Over.mk f₂) := by
  sorry

/-- **Theorem 5.20 (1), last claim** (`thm:arithmetic-toric-precise`).

Source statement: "In fact, the toric varieties $Y_1 \times_k \operatorname{Spec}(\overline{k})$ and
$Y_2 \times_k \operatorname{Spec}(\overline{k})$ over $\overline{k}$ have the same torus."

**The base changes of partners have the same torus.**  Every torus over $K$ with which the base
change of $Y_1$ to the algebraic closure $K$ is a toric variety acts on the base change of $Y_2$
such that this is a toric variety with the same torus. -/
theorem thm_arithmetic_toric_precise1_last_claim (hE : IsPartnerKernel f₁ f₂ E)
    {T' : Over (Spec (.of K))} [GrpObj T'] [IsSplitTorus K T']
    [a₁ : ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
    (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [hi : IsToricVariety i] :
    ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
      (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂)), IsToricVariety j := by
  sorry

/-- **Theorem 5.20 (2) and (3)** (`thm:arithmetic-toric-precise`).

Source statement: "There exist dense open subschemes $U_1 \subseteq Y_1$ and $U_2 \subseteq Y_2$, an
isomorphism $\phi\colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$, and an
integer $m$ such that $\mathbf{L}j^\ast E \cong \mathbf{R}(\operatorname{id}_{U_1}, \phi)_\ast
\mathcal{L}[m]$. Here $j\colon U_1 \times_k Y_2 \to Y_1 \times_k Y_2$ is the base change along $p_1$
of the inclusion of $U_1$ into $Y_1$, and $(\operatorname{id}_{U_1}, \phi)\colon U_1 \to U_1
\times_k Y_2$ is the graph morphism of the composition of $\phi$ with the inclusion of $U_2$ into
$Y_2$. Moreover, let $T^\prime$ be a torus over $\overline{k}$ such that $Y_1 \times_k
\operatorname{Spec}(\overline{k})$ is a toric variety with torus $T^\prime$. Then there exists an
action of $T^\prime$ on $Y_2 \times_k \operatorname{Spec}(\overline{k})$ with which $Y_2 \times_k
\operatorname{Spec}(\overline{k})$ is a toric variety with torus $T^\prime$. This action can be
chosen such that the base changes of $U_1$ and $U_2$ to $\overline{k}$ are stable under $T^\prime$,
and the base change of $\phi$ to $\overline{k}$ is equivariant for the actions of $T^\prime$.
Suppose that $Y_1$, with an action of a torus $T$ over $k$, is an arithmetic toric variety with
torus $T$. Then there exists an action of $T$ on $Y_2$ with which $Y_2$ is an arithmetic toric
variety with torus $T$. Moreover, $U_1$, $U_2$, and $\phi$ in (2) can be chosen such that $U_1$ and
$U_2$ are stable under $T$ and $\phi$ is equivariant for the actions of $T$."

**The birational map between an arithmetic toric variety and its partner.** Let $Y_1$ be an
arithmetic toric variety over $k$, let $E$ be a kernel that makes $Y_1$ and $Y_2$ Fourier–Mukai
partners, and let $U_i \subseteq Y_i$ be the open subscheme of the points over which
$\operatorname{Supp}(E)$ has finite fibres. Then $U_1$ and $U_2$ are dense, and there are an
isomorphism $\phi \colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$ and an
integer $m$ such that the restriction of $E$ to $U_1 \times_k Y_2$ is the derived pushforward of
$\mathcal{L}[m]$ along the graph of $\phi$. Moreover:

* for every torus $T'$ over $K$ with which the base change of $Y_1$ is a toric variety, $T'$ acts on
  the base change of $Y_2$ such that this is a toric variety with torus $T'$, the base changes of
  $U_1$ and $U_2$ are stable, and the base change of $\phi$ is equivariant;
* for every torus $T$ over $k$ with which $Y_1$ is an arithmetic toric variety, $T$ acts on $Y_2$
  such that $Y_2$ is an arithmetic toric variety with torus $T$, $U_1$ and $U_2$ are stable, and
  $\phi$ is equivariant.

The same $U_1$, $U_2$ and $\phi$ serve for all tori
$T'$ and $T$; in particular they can be chosen for a given one. -/
theorem thm_arithmetic_toric_precise_two_and_three (hE : IsPartnerKernel f₁ f₂ E)
    (h : IsArithmeticToric K (Over.mk f₁)) :
    Dense (hE.pointLocusFst : Set Y₁) ∧ Dense (hE.pointLocusSnd : Set Y₂) ∧
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (L : hE.pointLocusFst.toScheme.Modules)
      (_ : DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L) (m : ℤ),
      Nonempty ((Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj
        E ≅
        (Scheme.Modules.derivedPushforward
          (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd).left
            ((Category.id_comp _).trans
              (Over.w (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd)).symm))).obj
          (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) ∧
      (∃ φ' : overOpen (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) ≅
          overOpen (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd),
        IsBaseChangeOf K φ.hom φ'.hom ∧
        ∀ (T' : Over (Spec (.of K))) [GrpObj T'] [IsSplitTorus K T']
          [ModObj T' ((fieldExtension K).obj (Over.mk f₁))]
          (i : T' ⟶ (fieldExtension K).obj (Over.mk f₁)) [IsToricVariety i],
          ∃ (_ : ModObj T' ((fieldExtension K).obj (Over.mk f₂)))
            (j : T' ⟶ (fieldExtension K).obj (Over.mk f₂))
            (h₁ : IsStable T' (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst))
            (h₂ : IsStable T' (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd)),
            IsToricVariety j ∧
              letI := h₁.modObj; letI := h₂.modObj; IsModHom T' φ'.hom) ∧
      ∀ (T : Over (Spec (.of k))) [GrpObj T] [IsTorus K T] [ModObj T (Over.mk f₁)],
        IsArithmeticToricVariety K T (Over.mk f₁) →
        ∃ (_ : ModObj T (Over.mk f₂))
          (h₁ : IsStable (Z := Over.mk f₁) T hE.pointLocusFst)
          (h₂ : IsStable (Z := Over.mk f₂) T hE.pointLocusSnd),
          IsArithmeticToricVariety K T (Over.mk f₂) ∧
            letI := h₁.modObj; letI := h₂.modObj; IsModHom T φ.hom := by
  sorry

end

end

/-! ## Introduction (Section 1) -/

section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
    AlgebraicGeometry.Scheme.Modules DCAG.Toric DCAG.CompleteIntersection
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [IsProper f₁] [IsProper f₂] {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Theorem 1.1** (`thm:main`).

Source statement: "Let $k$ be a field. Suppose $Y_1$ and $Y_2$ are proper $k$-schemes which are
Fourier--Mukai partners over $k$. Then $Y_1$ is an arithmetic toric variety over $k$ if, and only
if, $Y_2$ is such. In particular, if $k$ is algebraically closed, then toricness is a Fourier--Mukai
invariant."

**Toricness is a Fourier–Mukai invariant.**  Let $Y_1$ and $Y_2$ be proper schemes over a field
$k$ which are Fourier–Mukai partners, and let $K$ be an algebraic closure of $k$.  Then $Y_1$ is an
arithmetic toric variety if and only if $Y_2$ is.  In particular, if $k$ is algebraically closed,
then $Y_1$ is a toric variety if and only if $Y_2$ is. -/
theorem thm_main
    (h : AreFourierMukaiPartners f₁ f₂) :
    (IsArithmeticToric K (Over.mk f₁) ↔ IsArithmeticToric K (Over.mk f₂)) ∧
      (IsAlgClosed k → (IsToric (Over.mk f₁) ↔ IsToric (Over.mk f₂))) := by
  sorry

end

end

end Lan26n
