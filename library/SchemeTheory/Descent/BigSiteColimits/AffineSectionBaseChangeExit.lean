/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineSectionBaseChangeExit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyCechProjections
public import SchemeTheory.Descent.BigSiteColimits.AffineDescentDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineTripleOverlap

public import SchemeTheory.Descent.BigSiteColimits.AffineMemberBaseChange

public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity
public import SchemeTheory.Descent.BigSiteColimits.AffineGeneratedRelations
public import SchemeTheory.Descent.BigSiteColimits.AffineDescent
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Tensor

public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# Exiting the family descent engine through bijectivity

Flat descent along a covering family produces, from the member-wise base-change comparisons over
the double and the triple overlaps, a descent datum on the product of the modules of sections over
the members.  `SheafOfModules.sectionSpan_eq_top_of_family_cancelBaseChange` exits that datum
through `Module.Descent.span_range_eq_top_of_comparison`, which keeps only one inclusion of the
sheaf axiom and concludes a span condition.  This file exits the same datum through
`Module.Descent.bijective_liftBaseChange_of_comparison` instead, which keeps both, and concludes
that the sections over each member are the base change of the sections over the object covered.

Three things separate the two exits.  The bijective exit needs the *separatedness* half of the
sheaf axiom as well as the amalgamation half, which is `SheafOfModules.injective_restrict`; it
needs the description of the descended module as an equivalence rather than as one implication,
whose extra direction is functoriality of restriction across the fibre product squares; and its
conclusion is bijectivity of a base change along the product of the coefficient rings of the
members, which has to be split into the individual members before a consumer can use it.  That
last step is `Module.BaseChange.exists_piAddEquiv`, exactly as in
`Module.BaseChange.mem_range_of_forall_mem_range_of_liftBaseChange`: the base change along the
product is a module over the product while each member's is a module over that member, so the
comparison between them is additive and no single ring is available over which it could be linear.

## Main results

* `Module.BaseChange.bijective_liftBaseChange_trans`: **two base changes compose**.  If the
  sections over an intermediate ring are the base change of those over the base and the sections
  over the top ring are the base change of those over the intermediate one, then they are the base
  change of those over the base.
* `Module.BaseChange.bijective_liftBaseChange_pi_apply`: **a base change along a finite product of
  rings is a product of base changes**, read at one factor.
* `SheafOfModules.exists_restrictₛₗ_eq_iff_pairwise_eq`: the locus where the two restrictions to
  the double overlaps of a covering family agree is exactly the set of families of restrictions of
  a single section, which is the sheaf axiom in the form the descended module of a family descent
  datum is cut out by.
* `SheafOfModules.bijective_liftBaseChange_of_family_cancelBaseChange`: **the sections over each
  member of a covering family are the base change of the sections over the object covered**, from
  the member-wise base-change comparisons over the double and the triple overlaps.  This is
  `SheafOfModules.sectionSpan_eq_top_of_family_cancelBaseChange` with its conclusion strengthened
  from a span to a bijection.

## Implementation notes

The comparison the span condition consumes is between the sections over the object the slice is
taken at and the sections over an affine object lying over a member of the covering family, and it
is **not** obtainable from a global presentation at the object the slice is taken at:
quasi-coherence never provides one there.  It is obtained in two steps instead — flat descent along
the family from the object to a member, then a presentation at a member of the family
quasi-coherence does provide — composed by
`Module.BaseChange.bijective_liftBaseChange_trans`.

The rings of global functions on the scheme underlying the object the slice is taken at are written
both as `p.obj x` and as `p.obj (Over.mk (𝟙 x)).left`.  The two are the same ring definitionally
but instance search does not identify them, so each algebra and module structure over that ring
whose consumer is stated at the second spelling is bound a second time with the same value.

`Module.BaseChange.bijective_liftBaseChange_pi_apply` takes the map to the product and the maps to
the factors as separate data related by a hypothesis, rather than projecting the first, so that the
conclusion speaks of the map a consumer already holds; the same shape is used throughout the
`SheafOfModules` statements below, where the maps are restrictions of a sheaf of modules and a
consumer holds them as linear maps built out of the restriction maps.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace Module.BaseChange

/-- **Two base changes compose.**  Let `A → Bc → Cc` be a tower of commutative rings, let `ρ₁`
carry an `A`-module `M` to a `Bc`-module `N` and `ρ₂` carry `N` to a `Cc`-module `P`, and let `ρ`
be their composite.  If the base change of `ρ₁` along `A → Bc` and the base change of `ρ₂` along
`Bc → Cc` are bijective, so is the base change of `ρ` along `A → Cc`.

The identification used is `TensorProduct.AlgebraTensorModule.cancelBaseChange`, which exhibits
`Cc ⊗[A] M` as `Cc ⊗[Bc] (Bc ⊗[A] M)`; tensoring the first comparison with `Cc` over `Bc` then
turns it into `Cc ⊗[Bc] N`, where the second comparison applies. -/
theorem bijective_liftBaseChange_trans
    (A Bc Cc : Type*) [CommRing A] [CommRing Bc] [CommRing Cc]
    [Algebra A Bc] [Algebra Bc Cc] [Algebra A Cc] [IsScalarTower A Bc Cc]
    {M N P : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module Bc N] [IsScalarTower A Bc N]
    [AddCommGroup P] [Module A P] [Module Bc P] [Module Cc P]
    [IsScalarTower A Bc P] [IsScalarTower Bc Cc P] [IsScalarTower A Cc P]
    (ρ₁ : M →ₗ[A] N) (ρ₂ : N →ₗ[Bc] P) (ρ : M →ₗ[A] P) (hρ : ∀ m, ρ m = ρ₂ (ρ₁ m))
    (h₁ : Function.Bijective (ρ₁.liftBaseChange Bc))
    (h₂ : Function.Bijective (ρ₂.liftBaseChange Cc)) :
    Function.Bijective (ρ.liftBaseChange Cc) := by
  set e₁ : Bc ⊗[A] M ≃ₗ[Bc] N := LinearEquiv.ofBijective (ρ₁.liftBaseChange Bc) h₁ with he₁
  set Φ : Cc ⊗[A] M ≃ₗ[Cc] Cc ⊗[Bc] N :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A Bc Cc Cc M).symm.trans
      (LinearEquiv.baseChange Bc Cc (Bc ⊗[A] M) N e₁) with hΦ
  have key : ∀ z, ρ.liftBaseChange Cc z = ρ₂.liftBaseChange Cc (Φ z) := by
    intro z
    induction z with
    | tmul c m =>
      rw [LinearMap.liftBaseChange_tmul, hΦ]
      have h0 : Φ (c ⊗ₜ[A] m) = c ⊗ₜ[Bc] ρ₁ m := by
        rw [hΦ]
        change (LinearEquiv.baseChange Bc Cc (Bc ⊗[A] M) N e₁)
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange A Bc Cc Cc M).symm
            (c ⊗ₜ[A] m)) = _
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          LinearEquiv.baseChange_tmul, he₁]
        congr 1
        change (ρ₁.liftBaseChange Bc) ((1 : Bc) ⊗ₜ[A] m) = ρ₁ m
        rw [LinearMap.liftBaseChange_tmul, one_smul]
      rw [← hΦ, h0, LinearMap.liftBaseChange_tmul, hρ]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add]
  refine ⟨fun z z' hzz' => Φ.injective (h₂.1 ((key z).symm.trans (hzz'.trans (key z')))), ?_⟩
  intro q
  obtain ⟨y, hy⟩ := h₂.2 q
  exact ⟨Φ.symm y, (key _).trans (by rw [Φ.apply_symm_apply, hy])⟩

/-- **A base change along a finite product of rings is a product of base changes**, read at one
factor.  Let `ρ` carry an `A`-module `M` to the product of modules `Ni i`, with `ρi i` its value at
the `i`-th factor.  If the base change of `ρ` along `A → ∀ i, Bi i` is bijective, so is the base
change of each `ρi i` along `A → Bi i`.

The identification of `(∀ i, Bi i) ⊗[A] M` with `∀ i, Bi i ⊗[A] M` is
`Module.BaseChange.exists_piAddEquiv`, which is additive: the left-hand side is a module over the
product and the `i`-th factor of the right-hand side over `Bi i`, so there is no ring over which it
could be stated as a linear map.  Both halves of the conclusion are read off at one factor by
extending an element of that factor to the family which is zero elsewhere. -/
theorem bijective_liftBaseChange_pi_apply
    (A : Type*) [CommRing A] {ιi : Type*} [Finite ιi] (Bi : ιi → Type*)
    [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    {M : Type*} [AddCommGroup M] [Module A M]
    (Ni : ιi → Type*) [∀ i, AddCommGroup (Ni i)] [∀ i, Module A (Ni i)]
    [∀ i, Module (Bi i) (Ni i)] [∀ i, IsScalarTower A (Bi i) (Ni i)]
    (ρ : M →ₗ[A] ∀ i, Ni i) (ρi : ∀ i, M →ₗ[A] Ni i)
    (hρ : ∀ (m : M) (i : ιi), ρ m i = ρi i m)
    (h : Function.Bijective (ρ.liftBaseChange (∀ i, Bi i))) (i : ιi) :
    Function.Bijective ((ρi i).liftBaseChange (Bi i)) := by
  classical
  obtain ⟨E, hE⟩ := exists_piAddEquiv A M Bi (fun i => Bi i ⊗[A] M) fun _ => AddEquiv.refl _
  have hE' : ∀ (b : ∀ i, Bi i) (m : M) (j : ιi), E (b ⊗ₜ[A] m) j = b j ⊗ₜ[A] m := hE
  have key : ∀ (z : (∀ i, Bi i) ⊗[A] M) (j : ιi),
      ρ.liftBaseChange (∀ i, Bi i) z j = (ρi j).liftBaseChange (Bi j) (E z j) := by
    intro z
    induction z with
    | tmul b m =>
      intro j
      rw [LinearMap.liftBaseChange_tmul, show (b • ρ m) j = b j • ρ m j from rfl, hρ, hE',
        LinearMap.liftBaseChange_tmul]
    | add z z' hz hz' =>
      intro j
      rw [map_add, Pi.add_apply, hz, hz',
        show E (z + z') j = E z j + E z' j from congrFun (map_add E z z') j, map_add]
  refine ⟨fun z z' hzz' => ?_, fun y => ?_⟩
  · have hw : ρ.liftBaseChange (∀ i, Bi i) (E.symm (Function.update 0 i z)) =
        ρ.liftBaseChange (∀ i, Bi i) (E.symm (Function.update 0 i z')) := by
      refine funext fun j => ?_
      rw [key, key, E.apply_symm_apply, E.apply_symm_apply]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_self]
        exact hzz'
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have := congrFun (E.symm.injective (h.1 hw)) i
    rwa [Function.update_self, Function.update_self] at this
  · obtain ⟨z, hz⟩ := h.2 (Function.update 0 i y)
    refine ⟨E z i, ?_⟩
    rw [← key, hz, Function.update_self]

end Module.BaseChange

namespace SheafOfModules

universe w uC vC r m

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- **A family of sections over the members of a covering family agrees on the double overlaps
exactly when it is the family of restrictions of a single section.**

The forward implication is `SheafOfModules.exists_restrictₛₗ_eq_of_pairwise_eq`, the amalgamation
half of the sheaf axiom.  The converse is functoriality of restriction together with the
commutation of the fibre product square: both restrictions of a restricted section to an overlap
are its restriction along the common composite.

This is the description of the descended module of a family descent datum which
`Module.Descent.bijective_liftBaseChange_of_comparison` consumes.  The span exit
`Module.Descent.span_range_eq_top_of_comparison` uses only the forward implication; the converse is
what the bijective exit adds. -/
theorem exists_restrictₛₗ_eq_iff_pairwise_eq (N : SheafOfModules.{m} R) {T : C} {ι : Type w}
    {Y : ι → C} (g : ∀ i, Y i ⟶ T) {Pb : ι → ι → C}
    (pr₁ : ∀ i j, Pb i j ⟶ Y i) (pr₂ : ∀ i j, Pb i j ⟶ Y j)
    (hpb : ∀ i j, IsPullback (pr₁ i j) (pr₂ i j) (g i) (g j))
    (hcov : Sieve.ofArrows Y g ∈ J T) (uu : ∀ i, N.val.obj (op (Y i))) :
    (∀ i j, N.val.restrictₛₗ (pr₁ i j).op (uu i) =
        N.val.restrictₛₗ (pr₂ i j).op (uu j)) ↔
      ∃ n : N.val.obj (op T), ∀ i, N.val.restrictₛₗ (g i).op n = uu i :=
  ⟨N.exists_restrictₛₗ_eq_of_pairwise_eq g pr₁ pr₂ hpb hcov uu, by
    rintro ⟨n, hn⟩ i j
    rw [← hn i, ← hn j, N.val.restrictₛₗ_restrictₛₗ_op, N.val.restrictₛₗ_restrictₛₗ_op,
      (hpb i j).w]⟩

/-- **The sections over each member of a covering family are the base change of the sections over
the object covered**, from the member-wise base-change comparisons over the overlaps.

This is `SheafOfModules.sectionSpan_eq_top_of_family_cancelBaseChange` with its conclusion
strengthened from a span to a bijection, and with exactly the same hypotheses about the geometry of
the overlaps and about the rings: the two factorisations of the identity through a diagonal, the
three commutations of a triple overlap, the fibre product squares, the ring isomorphisms exhibiting
the coefficient ring of an overlap as a tensor product, the semilinearity of restriction along the
four projections, and the two bijectivity statements `hbij₂` and `hbij₃`.

The strengthening is paid for in three places.  The descent datum is exited through
`Module.Descent.bijective_liftBaseChange_of_comparison` rather than through
`Module.Descent.span_range_eq_top_of_comparison`, which asks for the sheaf axiom as an equivalence
(`SheafOfModules.exists_restrictₛₗ_eq_iff_pairwise_eq`) and for injectivity of the restriction to
the members (`SheafOfModules.injective_restrict`, the separatedness half of the sheaf axiom, which
a span condition does not use).  Its conclusion is bijectivity of the base change along the product
of the coefficient rings of the members, which
`Module.BaseChange.bijective_liftBaseChange_pi_apply` reads at a single member. -/
theorem bijective_liftBaseChange_of_family_cancelBaseChange (N : SheafOfModules.{m} R)
    {T : C} {ι : Type w} [Finite ι] {Y : ι → C} (g : ∀ i, Y i ⟶ T)
    {Pb : ι → ι → C} {Pb₃ : ι → ι → ι → C}
    (pr₁ : ∀ i j, Pb i j ⟶ Y i) (pr₂ : ∀ i j, Pb i j ⟶ Y j) (δ : ∀ i, Y i ⟶ Pb i i)
    (t₁₂ : ∀ i j k, Pb₃ i j k ⟶ Pb i j) (t₁₃ : ∀ i j k, Pb₃ i j k ⟶ Pb i k)
    (t₂₃ : ∀ i j k, Pb₃ i j k ⟶ Pb j k)
    (hδ₁ : ∀ i, δ i ≫ pr₁ i i = 𝟙 (Y i)) (hδ₂ : ∀ i, δ i ≫ pr₂ i i = 𝟙 (Y i))
    (hc₁ : ∀ i j k, t₁₂ i j k ≫ pr₁ i j = t₁₃ i j k ≫ pr₁ i k)
    (hc₂ : ∀ i j k, t₁₂ i j k ≫ pr₂ i j = t₂₃ i j k ≫ pr₁ j k)
    (hc₃ : ∀ i j k, t₁₃ i j k ≫ pr₂ i k = t₂₃ i j k ≫ pr₂ j k)
    (hpb : ∀ i j, IsPullback (pr₁ i j) (pr₂ i j) (g i) (g j))
    (hcov : Sieve.ofArrows Y g ∈ J T)
    (A : Type*) [CommRing A] (Bi : ι → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (D : ι → ι → Type*) [∀ i j, CommRing (D i j)] [∀ i j, Algebra A (D i j)]
    [∀ i j, Algebra (Bi j) (D i j)]
    (D₃ : ι → ι → ι → Type*) [∀ i j k, CommRing (D₃ i j k)]
    [∀ i j k, Algebra (D j k) (D₃ i j k)]
    [Module A (N.val.obj (op T))]
    [∀ i, Module A (N.val.obj (op (Y i)))] [∀ i, Module (Bi i) (N.val.obj (op (Y i)))]
    [∀ i, IsScalarTower A (Bi i) (N.val.obj (op (Y i)))]
    [∀ i j, Module A (N.val.obj (op (Pb i j)))] [∀ i j, Module (Bi j) (N.val.obj (op (Pb i j)))]
    [∀ i j, Module (D i j) (N.val.obj (op (Pb i j)))]
    [∀ i j, IsScalarTower A (Bi j) (N.val.obj (op (Pb i j)))]
    [∀ i j, IsScalarTower (Bi j) (D i j) (N.val.obj (op (Pb i j)))]
    [∀ i j, IsScalarTower A (D i j) (N.val.obj (op (Pb i j)))]
    [∀ i j k, Module A (N.val.obj (op (Pb₃ i j k)))]
    [∀ i j k, Module (D j k) (N.val.obj (op (Pb₃ i j k)))]
    [∀ i j k, Module (D₃ i j k) (N.val.obj (op (Pb₃ i j k)))]
    [∀ i j k, IsScalarTower A (D j k) (N.val.obj (op (Pb₃ i j k)))]
    [∀ i j k, IsScalarTower (D j k) (D₃ i j k) (N.val.obj (op (Pb₃ i j k)))]
    [Module.Flat A (∀ i, Bi i)]
    (v₁ : ∀ i j, Bi i →+* D i j) (ψ : ∀ i j, Bi i ⊗[A] Bi j ≃+* D i j)
    (hv : ∀ (i j : ι) (b : Bi i), ψ i j (b ⊗ₜ[A] (1 : Bi j)) = v₁ i j b)
    (hw : ∀ (i j : ι) (c : Bi j), ψ i j ((1 : Bi i) ⊗ₜ[A] c) = algebraMap (Bi j) (D i j) c)
    (u₁ : ∀ i j k, Bi i →+* D₃ i j k) (ψ₃ : ∀ i j k, Bi i ⊗[A] D j k ≃+* D₃ i j k)
    (hu : ∀ (i j k : ι) (b : Bi i), ψ₃ i j k (b ⊗ₜ[A] (1 : D j k)) = u₁ i j k b)
    (hw₃ : ∀ (i j k : ι) (d : D j k),
      ψ₃ i j k ((1 : Bi i) ⊗ₜ[A] d) = algebraMap (D j k) (D₃ i j k) d)
    (w₁₂ : ∀ i j k, D i j →+* D₃ i j k) (w₁₃ : ∀ i j k, D i k →+* D₃ i j k)
    (wδ : ∀ i, D i i →+* Bi i)
    (hwδ : ∀ (i : ι) (b : Bi i), wδ i (v₁ i i b) = b)
    (h₁₂ : ∀ (i j k : ι) (b : Bi i), w₁₂ i j k (v₁ i j b) = u₁ i j k b)
    (h₁₃ : ∀ (i j k : ι) (b : Bi i), w₁₃ i j k (v₁ i k b) = u₁ i j k b)
    (hsmq₁ : ∀ (i j : ι) (b : Bi i) (n : N.val.obj (op (Y i))),
      N.val.restrictₛₗ (pr₁ i j).op (b • n) = v₁ i j b • N.val.restrictₛₗ (pr₁ i j).op n)
    (hsmδ : ∀ (i : ι) (d : D i i) (ww : N.val.obj (op (Pb i i))),
      N.val.restrictₛₗ (δ i).op (d • ww) = wδ i d • N.val.restrictₛₗ (δ i).op ww)
    (hsm₁₂ : ∀ (i j k : ι) (d : D i j) (ww : N.val.obj (op (Pb i j))),
      N.val.restrictₛₗ (t₁₂ i j k).op (d • ww) =
        w₁₂ i j k d • N.val.restrictₛₗ (t₁₂ i j k).op ww)
    (hsm₁₃ : ∀ (i j k : ι) (d : D i k) (ww : N.val.obj (op (Pb i k))),
      N.val.restrictₛₗ (t₁₃ i j k).op (d • ww) =
        w₁₃ i j k d • N.val.restrictₛₗ (t₁₃ i j k).op ww)
    (ρ₂ : ∀ i j, N.val.obj (op (Y j)) →ₗ[Bi j] N.val.obj (op (Pb i j)))
    (hρ₂ : ∀ (i j : ι) (n : N.val.obj (op (Y j))),
      ρ₂ i j n = N.val.restrictₛₗ (pr₂ i j).op n)
    (hbij₂ : ∀ i j, Function.Bijective ((ρ₂ i j).liftBaseChange (D i j)))
    (ρ₃ : ∀ i j k, N.val.obj (op (Pb j k)) →ₗ[D j k] N.val.obj (op (Pb₃ i j k)))
    (hρ₃ : ∀ (i j k : ι) (ww : N.val.obj (op (Pb j k))),
      ρ₃ i j k ww = N.val.restrictₛₗ (t₂₃ i j k).op ww)
    (hbij₃ : ∀ i j k, Function.Bijective ((ρ₃ i j k).liftBaseChange (D₃ i j k)))
    (ρ : N.val.obj (op T) →ₗ[A] ∀ i, N.val.obj (op (Y i)))
    (hρ : ∀ (n : N.val.obj (op T)) (i : ι), ρ n i = N.val.restrictₛₗ (g i).op n)
    (ρmem : ∀ i, N.val.obj (op T) →ₗ[A] N.val.obj (op (Y i)))
    (hρmem : ∀ (i : ι) (n : N.val.obj (op T)), ρmem i n = N.val.restrictₛₗ (g i).op n)
    (i : ι) :
    Function.Bijective ((ρmem i).liftBaseChange (Bi i)) := by
  obtain ⟨e, e₃, he, he₃, he₃tmul⟩ := Module.Descent.exists_cancelBaseChange_pi_pair A Bi D D₃
    v₁ ψ hv hw u₁ ψ₃ hu hw₃ ρ₂ hbij₂ ρ₃ hbij₃
  obtain ⟨d, hd⟩ := PresheafOfModules.exists_family_datum_of_baseChange pr₁ pr₂ δ t₁₂ t₁₃ t₂₃
    hδ₁ hδ₂ hc₁ hc₂ hc₃ A Bi D D₃ v₁ u₁ w₁₂ w₁₃ wδ hwδ h₁₂ h₁₃ hsmq₁ hsmδ hsm₁₂ hsm₁₃
    e (fun s uu a b => by rw [he, hρ₂]) e₃ he₃ (fun s y a b c => by rw [he₃tmul, hρ₃])
  have hinj : Function.Injective ρ := fun n n' hnn' =>
    N.injective_restrict g hcov (funext fun j =>
      show N.val.restrictₛₗ (g j).op n = N.val.restrictₛₗ (g j).op n' by
        rw [← hρ n j, ← hρ n' j, hnn'])
  have hone : ∀ (uu : ∀ i, N.val.obj (op (Y i))) (a b : ι),
      e ((1 : ∀ i, Bi i) ⊗ₜ[A] uu) a b = N.val.restrictₛₗ (pr₂ a b).op (uu b) := fun uu a b => by
    rw [he, hρ₂, Pi.one_apply, map_one, one_smul]
  have hmem : ∀ uu : ∀ i, N.val.obj (op (Y i)),
      (fun a b => N.val.restrictₛₗ (pr₁ a b).op (uu a)) =
          (fun a b => e ((1 : ∀ i, Bi i) ⊗ₜ[A] uu) a b) ↔
        uu ∈ LinearMap.range ρ := by
    intro uu
    refine Iff.trans ⟨fun hpq a b => ?_, fun hag => funext fun a => funext fun b => ?_⟩
      ((N.exists_restrictₛₗ_eq_iff_pairwise_eq g pr₁ pr₂ hpb hcov uu).trans ?_)
    · rw [← hone uu a b]
      exact congrFun (congrFun hpq a) b
    · rw [hone uu a b]
      exact hag a b
    · exact ⟨fun ⟨n, hn⟩ => ⟨n, funext fun a => (hρ n a).trans (hn a)⟩,
        fun ⟨n, hn⟩ => ⟨n, fun a => (hρ n a).symm.trans (congrFun hn a)⟩⟩
  have hbijpi : Function.Bijective (ρ.liftBaseChange (∀ i, Bi i)) :=
    Module.Descent.bijective_liftBaseChange_of_comparison A (∀ i, Bi i) d e e.injective
      (fun uu a b => N.val.restrictₛₗ (pr₁ a b).op (uu a))
      (fun uu a b => e ((1 : ∀ i, Bi i) ⊗ₜ[A] uu) a b)
      (fun uu => funext fun a => funext fun b => (hd uu a b).symm) (fun _ => rfl) ρ hinj hmem
  exact Module.BaseChange.bijective_liftBaseChange_pi_apply A Bi
    (fun j => N.val.obj (op (Y j))) ρ ρmem
    (fun n j => (hρ n j).trans (hρmem j n).symm) hbijpi i

end SheafOfModules

end
