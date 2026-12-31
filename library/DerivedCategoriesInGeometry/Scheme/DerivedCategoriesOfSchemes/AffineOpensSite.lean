/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineSiteQuasiCoherentObjects
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.GeneratingFamily
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.GeneratingFamilyAlongAdjunction
public import Preliminaries.DerivedCategories.WeakBrownRepresentability
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
import Preliminaries.Tags.StacksAttribute

/-!
# The small affine Zariski site of a scheme

Let `X` be a scheme. The affine opens of `X`, with all inclusions, form a small category in the
universe of `X` ([Stacks, Tag 0GZX]). With the Zariski topology and with the chaotic topology, where
every presheaf is a sheaf, it is a ringed site. For the chaotic topology the complexes with
quasi-coherent cohomology form the category `QC(X_affine, 𝒪)` of the objects `K` for which
`RΓ(U, K) ⊗^L_{𝒪(U)} 𝒪(V) ⟶ RΓ(V, K)` is an isomorphism for all `V ⊆ U`
(`DCAG.ModulesOnACategory.QuasiCoherentEquivalence.QC`, [Stacks, Tag 0GYV]). They have a
*generating family* `E_i`, indexed by a type in the universe of `X`: every nonzero object receives a
nonzero morphism from some `E_i`, and every morphism from some `E_i` to a countable direct sum
`⨁ K_n` factors through a direct sum of morphisms `E_{j(n)} ⟶ K_n` ([Stacks, Tag 0GYG]).

## Main definitions

* `AlgebraicGeometry.Scheme.affineOpensToOpens`: the inclusion functor from the affine opens of
  `X` to all opens of `X`. It is full and faithful, and a dense subsite for the Zariski topology.
* `AlgebraicGeometry.Scheme.affineOpensTopology`: the Zariski topology on the affine opens of
  `X`, induced from `TopologicalSpace.Opens.grothendieckTopology`.
* `AlgebraicGeometry.Scheme.affineZariskiRingedSite`: the ringed site
  `(X_{affine, Zar}, 𝒪)`, for the Zariski topology ([Stacks, Tag 0GZZ] (3)).
* `AlgebraicGeometry.Scheme.affineChaoticRingedSite`: the ringed site `(X_affine, 𝒪)`, the
  same category and structure sheaf with the chaotic topology ([Stacks, Tag 0GZZ] (4)).
* `AlgebraicGeometry.affineChaoticBaseChangeData`: derived base-change data for its structure
  sheaf.

## Main results

* `AlgebraicGeometry.Scheme.mem_affineOpensTopology`: a sieve on an affine open `U` covers it
  exactly when its members cover `U` pointwise, so the topology is the Zariski one.
* `AlgebraicGeometry.flat_presheaf_map_of_isAffineOpen`: the restriction homomorphism
  `Γ(X, U) ⟶ Γ(X, V)` attached to an inclusion `V ≤ U` of affine opens is flat.
* `AlgebraicGeometry.affineChaotic_isQC_eq_hasQuasicoherentCohomology` and
  `AlgebraicGeometry.affineChaoticDerivedQuasiCoherentEquivQC`: `D_QCoh`
  and `QC` are equal as subcategories of `D(X_affine, 𝒪)`, hence equivalent
  ([Stacks, Tag 0GZZ], (4) and (5)).
* `AlgebraicGeometry.exists_generating_family_affineChaoticDerivedQuasiCoherent` and
  `AlgebraicGeometry.exists_generating_family_qcohCohomology_affineChaotic`: a generating
  family for `QC(X_affine, 𝒪)` and for `D_QCoh(X_affine, 𝒪)`.
* `AlgebraicGeometry.affineChaotic_qcohCohomologyProperty_isClosedUnderColimitsOfShape`:
  `D_QCoh(X_affine, 𝒪)` is closed under arbitrary direct sums.

## References

* [Stacks, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks, Tag 0GZX](https://stacks.math.columbia.edu/tag/0GZX)
* [Stacks, Tag 0GZR](https://stacks.math.columbia.edu/tag/0GZR)
* [Stacks, Tag 0GZ0](https://stacks.math.columbia.edu/tag/0GZ0)
* [Stacks, Tag 0GYZ](https://stacks.math.columbia.edu/tag/0GYZ)
* [Stacks, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
* [Stacks, Tag 0GYW](https://stacks.math.columbia.edu/tag/0GYW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated.Opposite

universe w u t

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-! ### The site of affine opens -/

/-- The inclusion of the affine opens of `X` into all opens of `X`, as a functor between the
order categories. The affine opens of a scheme in `Scheme.{u}` form a `Type u`, and the
inclusion order gives them morphisms in `Type u` as well. -/
def Scheme.affineOpensToOpens : X.affineOpens ⥤ X.Opens :=
  Monotone.functor (f := fun U : X.affineOpens ↦ (U : X.Opens)) fun _ _ h ↦ h

/-- The inclusion `Scheme.affineOpensToOpens` sends an affine open to its underlying open. -/
@[simp]
theorem Scheme.affineOpensToOpens_obj (U : X.affineOpens) :
    X.affineOpensToOpens.obj U = (U : X.Opens) := rfl

/-- The inclusion of the affine opens is full: an inclusion of affine opens is an arrow of the
site. This is the point at which the site of [Stacks, Tag 0GZX] differs from Mathlib's
`AlgebraicGeometry.Scheme.AffineZariskiSite`, whose arrows are only the basic opens. -/
instance : X.affineOpensToOpens.Full where
  map_surjective f := ⟨⟨⟨leOfHom f⟩⟩, rfl⟩

/-- The inclusion of the affine opens of `X` into all opens of `X` is faithful. -/
instance : X.affineOpensToOpens.Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- The affine opens are cover-dense in the opens of `X`: they form a basis of the topology,
by `AlgebraicGeometry.Scheme.isBasis_affineOpens`. -/
instance : X.affineOpensToOpens.IsCoverDense (Opens.grothendieckTopology X) where
  is_cover U := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    exact ⟨V, homOfLE hVU, ⟨⟨V, hV⟩, 𝟙 _, homOfLE hVU, rfl⟩, hxV⟩

/-- The Zariski topology on the affine opens of `X`, induced from the topology of `X.Opens`
along the cover-dense inclusion. By `AlgebraicGeometry.Scheme.mem_affineOpensTopology` a sieve
covers an affine open exactly when its members cover it pointwise, which is the Zariski topology
of [Stacks, Tag 0GZX]. -/
def Scheme.affineOpensTopology : GrothendieckTopology X.affineOpens :=
  X.affineOpensToOpens.inducedTopology (Opens.grothendieckTopology X)

/-- The inclusion of the affine opens is a dense subsite, for `Scheme.affineOpensTopology` and
the Zariski topology on the opens of `X`. -/
instance : X.affineOpensToOpens.IsDenseSubsite X.affineOpensTopology
    (Opens.grothendieckTopology X) := by
  unfold Scheme.affineOpensTopology; infer_instance

/-- The covers of the affine site are the Zariski covers. A sieve `S` on an affine open `U`
of `X` belongs to `Scheme.affineOpensTopology` exactly when every point of `U` lies in some
affine open admitting an arrow of `S` into `U`. -/
theorem Scheme.mem_affineOpensTopology {U : X.affineOpens} {S : Sieve U} :
    S ∈ X.affineOpensTopology U ↔
      ∀ x ∈ (U : X.Opens), ∃ (V : X.affineOpens) (f : V ⟶ U), S.arrows f ∧ x ∈ (V : X.Opens) := by
  rw [Scheme.affineOpensTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  refine forall₂_congr fun x _ ↦ ⟨?_, ?_⟩
  · rintro ⟨V, f, ⟨W, g, h, hg, rfl⟩, hxV⟩
    exact ⟨W, g, hg, leOfHom h hxV⟩
  · rintro ⟨W, g, hg, hxW⟩
    exact ⟨(W : X.Opens), homOfLE (leOfHom (X.affineOpensToOpens.map g)), ⟨W, g, 𝟙 _, hg, rfl⟩, hxW⟩

/-! ### The two ringed sites -/

/-- The ringed site `(X_{affine, Zar}, 𝒪)`: the affine opens of `X` with all inclusions as arrows
and the Zariski topology, carrying the restriction of the structure sheaf of `X`, `U ↦ Γ(X, U)`. -/
def Scheme.affineZariskiRingedSite : RingedSite.{u, u, u} :=
  affineRingedSite X.affineOpensTopology (Opens.grothendieckTopology X) X.affineOpensToOpens
    X.sheaf

/-- The ringed site `(X_affine, 𝒪)`: the affine opens of `X` with the chaotic topology. -/
def Scheme.affineChaoticRingedSite : RingedSite.{u, u, u} :=
  X.affineZariskiRingedSite.chaotic

/-- The Grothendieck topology of `Scheme.affineChaoticRingedSite` is the chaotic topology `⊥`. -/
@[simp]
theorem Scheme.affineChaoticRingedSite_J : X.affineChaoticRingedSite.J = ⊥ := rfl

/-! ### Flatness of the restriction homomorphisms -/

/-- The restriction homomorphisms between affine opens are flat. For affine opens `V ≤ U` of
a scheme `X` the restriction `Γ(X, U) ⟶ Γ(X, V)` is a flat ring homomorphism: the induced
morphism of schemes `X ∣_ᵤ V ⟶ X ∣_ᵤ U` is an open immersion between affine schemes, hence
flat, and `AlgebraicGeometry.Scheme.Hom.flat_appTop` reads that off on global functions. -/
theorem flat_presheaf_map_of_isAffineOpen {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) :
    RingHom.Flat (X.presheaf.map (homOfLE h).op).hom := by
  have : IsAffine (U : Scheme.{u}) := hU
  have : IsAffine (V : Scheme.{u}) := hV
  have hflat := Scheme.Hom.flat_appTop (X.homOfLE h)
  rw [Scheme.homOfLE_appTop] at hflat
  -- The two opens produced by `Scheme.homOfLE_appTop` are `V` and `U` only up to the
  -- simplifications below, so the inequality is transported rather than rewritten.
  have key : ∀ A B : X.Opens, A = V → B = U → ∀ e : A ≤ B,
      RingHom.Flat (X.presheaf.map (homOfLE e).op).hom →
        RingHom.Flat (X.presheaf.map (homOfLE h).op).hom := by
    rintro A B rfl rfl e hf
    exact hf
  exact key _ _ (by simp) (by simp) _ hflat

/-- The restriction homomorphisms of the structure sheaf of the affine site of `X` are flat; for
such a site with the chaotic topology `D_QCoh = QC` ([Stacks, Tag 0GZR]). -/
theorem flat_affineChaoticRingedSite_O_map {U V : X.affineChaoticRingedSite.Cᵒᵖ} (a : V ⟶ U) :
    RingHom.Flat (X.affineChaoticRingedSite.O.obj.map a).hom :=
  flat_presheaf_map_of_isAffineOpen X V.unop.2 U.unop.2 (leOfHom a.unop)

/-- The section rings of the structure sheaf of the affine site are commutative: they are rings
of functions on a scheme, which the structure sheaf delivers as objects of `CommRingCat`. -/
theorem mul_comm_affineChaoticRingedSite_ringSheaf (U : X.affineChaoticRingedSite.Cᵒᵖ)
    (x y : (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj.obj U) :
    x * y = y * x := by
  let _ : CommRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj.obj U) :=
    (X.affineChaoticRingedSite.O.obj.obj U).commRing
  exact mul_comm x y

/-! ### `QC(X_affine, 𝒪) = D_QCoh(X_affine, 𝒪)` -/

section BaseChange

open DCAG.ModulesOnACategory.QuasiCoherentEquivalence
open DCAG.ModulesOnACategory.QuasiCoherentCohomology
open DCAG.ModulesOnACategory (baseChangeDataOfComm)

/-- Derived base-change data on the affine site of `X`: the derived extension-of-scalars functors
along the restriction homomorphisms of the structure sheaf, with their adjunctions to derived
restriction of scalars. Its only input is commutativity of the section rings, so it exists for an
arbitrary scheme and an arbitrary module universe. -/
def affineChaoticBaseChangeData :
    BaseChangeData.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj :=
  baseChangeDataOfComm (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj
    (mul_comm_affineChaoticRingedSite_ringSheaf X)

/-- The subcategories `QC(X_affine, 𝒪)` and `D_QCoh(X_affine, 𝒪)` of `D(X_affine, 𝒪)` are equal
([Stacks, Tag 0GZZ], (4) and (5)). -/
theorem affineChaotic_isQC_eq_hasQuasicoherentCohomology
    (bc : BaseChangeData.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj) :
    isQCProperty.{w} bc = qcohCohomologyProperty.{w} X.affineChaoticRingedSite :=
  isQC_eq_hasQuasicoherentCohomology.{w} X.affineChaoticRingedSite rfl
    (fun a ↦ flat_affineChaoticRingedSite_O_map X a) bc

/-- The category `D_QCoh(X_affine, 𝒪)` is equivalent to the category `QC(X_affine, 𝒪)` of the
objects `K` with `RΓ(U, K) ⊗^L_{𝒪(U)} 𝒪(V) ≅ RΓ(V, K)` for all `V ⊆ U` ([Stacks, Tag 0GZZ], (4) and
(5)). -/
def affineChaoticDerivedQuasiCoherentEquivQC
    (bc : BaseChangeData.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O).obj) :
    (qcohCohomologyProperty.{w} X.affineChaoticRingedSite).FullSubcategory ≌ QC.{w} bc :=
  derivedQuasiCoherentEquivQC.{w} X.affineChaoticRingedSite rfl
    (fun a ↦ flat_affineChaoticRingedSite_O_map X a) bc

/-- The subcategory `D_QCoh(X_affine, 𝒪)` of `D(X_affine, 𝒪)` is closed under direct sums. -/
instance affineChaotic_qcohCohomologyProperty_isClosedUnderColimitsOfShape (J : Type t) :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (qcohCohomologyProperty.{w} X.affineChaoticRingedSite) (Discrete J) := by
  rw [← affineChaotic_isQC_eq_hasQuasicoherentCohomology.{w} X
    (affineChaoticBaseChangeData.{w} X)]
  exact isQC_isClosedUnderColimitsOfShape _ J

/-! ### The generating family -/

/-- For a scheme `X` there is a family of objects `E_i` of `QC(X_affine, 𝒪)`, indexed by a type in
the universe of `X`, such that every nonzero object receives a nonzero morphism from some `E_i`, and
every morphism from some `E_i` to a countable direct sum `∐ K_n` factors through a direct sum of
morphisms `E_{j(n)} ⟶ K_n` ([Stacks, Tag 0GYZ] for the affine site). -/
theorem exists_generating_family_affineChaoticDerivedQuasiCoherent :
    ∃ (ι : Type u) (E : ι → QC.{u} (affineChaoticBaseChangeData.{u} X)),
      (∀ K : QC.{u} (affineChaoticBaseChangeData.{u} X), ¬ IsZero K →
          ∃ (i : ι) (f : E i ⟶ K), f ≠ 0) ∧
        ∀ (K : ℕ → QC.{u} (affineChaoticBaseChangeData.{u} X)) (i : ι) (α : E i ⟶ ∐ K),
          ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ K n) (γ : E i ⟶ ∐ fun n ↦ E (j n)),
            α = γ ≫ Limits.Sigma.map β :=
  exists_qc_generating_family.{u} (affineChaoticBaseChangeData.{u} X)
    (mul_comm_affineChaoticRingedSite_ringSheaf X)

/-- The statement of `exists_generating_family_affineChaoticDerivedQuasiCoherent` for the category
`D_QCoh(X_affine, 𝒪)`. -/
theorem exists_generating_family_qcohCohomology_affineChaotic :
    ∃ (ι : Type u)
      (E : ι → (qcohCohomologyProperty.{u} X.affineChaoticRingedSite).FullSubcategory),
      (∀ K : (qcohCohomologyProperty.{u} X.affineChaoticRingedSite).FullSubcategory,
          ¬ IsZero K → ∃ (i : ι) (f : E i ⟶ K), f ≠ 0) ∧
        ∀ (K : ℕ → (qcohCohomologyProperty.{u} X.affineChaoticRingedSite).FullSubcategory)
          (i : ι) (α : E i ⟶ ∐ K),
          ∃ (k : ℕ → ι) (β : ∀ n, E (k n) ⟶ K n) (γ : E i ⟶ ∐ fun n ↦ E (k n)),
            α = γ ≫ Limits.Sigma.map β := by
  obtain ⟨ι, E, hE, hE'⟩ := exists_generating_family_affineChaoticDerivedQuasiCoherent X
  set e := (affineChaoticDerivedQuasiCoherentEquivQC.{u} X
    (affineChaoticBaseChangeData.{u} X)).symm with he
  have : e.functor.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have : e.inverse.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨h1, h2⟩ := CategoryTheory.exists_generating_family_of_equivalence e E hE hE'
  exact ⟨ι, _, h1, h2⟩

end BaseChange

end AlgebraicGeometry
