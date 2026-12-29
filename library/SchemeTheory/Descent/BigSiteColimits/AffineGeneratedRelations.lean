/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineGeneratedRelations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition

/-!
# The relations half of a global presentation follows from the presentation

A global presentation of a sheaf of modules on the slice site at an affine object exhibits it as
the cokernel of a map between coproducts of copies of the structure sheaf.  The *relations*
condition `SheafOfModules.HasGeneratedRelations` asks more: that the kernel of **every** covering
of the module by a coproduct of copies of the structure sheaf be again a quotient of such a
coproduct.  This file proves that the one implies the other, so that on those slice sites the two
halves of a global presentation are consequences of having one.

The module-theoretic core is already available.  A relation over an object `W` is a combination of
the restrictions of the relations over the base as soon as the base-change comparison of the
covering coproduct is surjective and that of the module presented is *injective*
(`Module.BaseChange.mem_span_image_ker_of_liftBaseChange`, right exactness of the tensor product
at the kernel).  Three things remain, and they are what this file supplies.

*The comparison for the module presented must be bijective, not merely surjective.*  That needs
the fourth exactness condition on the sections of the presentation — over an affine object a
section killed by the presenting morphism is a value of the presenting map — which a presentation
does not give away, because the sections of a cokernel in sheaves are not the cokernel of the
sections.  It is proved here from separatedness of the presheaf cokernel at the affine objects.

*The covering must be surjective on the sections over the base.*  This is the one statement which
is neither formal nor an instance of the surjectivity of a presenting morphism: the covering is an
arbitrary epimorphism, and
`AlgebraicGeometry.FibredSite.surjective_val_app_of_isColimit_of_isAffineOver` needs it to be a
cokernel of a morphism out of a coproduct, which is the conclusion being proved.  It is proved by
faithfully flat descent along a finite covering family of affine objects which is fppf in schemes:
the product of the rings of global functions on the members is faithfully flat over the ring of the
base, and membership in the image descends along it.  It is also indispensable — without it the
conclusion is false already for modules, since `ℤ --2--> ℤ` tensored with `ℤ/2` has a kernel which
the base change of the kernel does not reach.

*The kernel must be computed on sections.*  Evaluation at an object preserves finite limits, so a
limit kernel fork of sheaves of modules is one of modules over each object.

## Main results

* `Module.Descent.mem_range_of_mem_range_of_baseChangeHom`: **membership in the image descends
  along a faithfully flat base change presented by additive maps**, a surjection for the source
  and an injection for the target being all that is used.
* `Module.BaseChange.mem_range_of_forall_mem_range_of_liftBaseChange`: **joint detection of images
  by a finite family of base changes whose product of rings is faithfully flat.**
* `SheafOfModules.bijective_liftBaseChange_of_exact_sections`: the sections of a presented sheaf of
  modules over a covering object as a base change, in the named rather than existential form.
* `SheafOfModules.injective_val_app_of_isLimit_kernelFork` and
  `SheafOfModules.mem_range_val_app_of_isLimit_kernelFork`: a kernel of a morphism of sheaves of
  modules is a kernel on the sections over every object.
* `AlgebraicGeometry.FibredSite`'s
  `isLocallySpannedBySections_and_hasLocallySpannedRelations_of_hasGlobalPresentation`: both
  halves of the span condition on such a slice site.

## Implementation notes

The rings are the rings of global functions on the underlying schemes and the modules of sections
are modules over the rings of sections of the coefficient sheaf of rings, which are the same rings
definitionally (`AlgebraicGeometry.FibredSite.ringStructureSheafCore_over_obj_obj`).  They are
introduced by `inferInstanceAs`, the action of the ring of the base on the sections over a member
is `Module.compHom` along the induced map, and both scalar towers are then
`IsScalarTower.of_algebraMap_smul fun _ _ => rfl`; no instance is created.  The underlying schemes
are written out rather than abbreviated, because a `let`-bound scheme is lifted into an auxiliary
definition together with the module structures mentioning it and the lifting does not survive the
kernel.

The algebra structure along the arrow to the terminal object is needed in two syntactic forms, at
`p.obj x` and at `p.obj (Over.mk (𝟙 x)).left`: instance search does not identify them, so the
second is introduced as a second local definition with the same value.

`SheafOfModules.bijective_liftBaseChange_of_exact_sections` duplicates the hypotheses of
`SheafOfModules.exists_baseChangeEquiv_of_exact_sections` rather than being derived from it,
because an existentially quantified equivalence cannot be handed to a later hypothesis which must
speak of the same map: what the two descent statements consume is bijectivity of the base change
of the given restriction map itself.

The comparison for the base change along the product of the rings of the members of a covering
family is assembled from the member-wise comparisons additively, by
`Module.BaseChange.exists_piAddEquiv`: the base change along the product is a module over the
product while each member's is a module over that member, so no single ring is available over
which one linear comparison could be stated.  This is why
`Module.Descent.mem_range_of_mem_range_of_baseChangeHom` is stated for additive maps.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06WV](https://stacks.math.columbia.edu/tag/06WV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y v w u t

namespace Module.Descent

variable (A Sa : Type*) [CommRing A] [CommRing Sa] [Algebra A Sa] [Module.FaithfullyFlat A Sa]

/-- **Membership in the image descends along a faithfully flat base change presented by additive
maps.**  This is `Module.Descent.mem_range_of_mem_range_of_baseChangeEquiv` with the two linear
equivalences weakened to a surjection for the source and an injection for the target: those are
the only two properties its proof uses, and the base change along a finite product of rings is
compared with a product of base changes additively only. -/
theorem mem_range_of_mem_range_of_baseChangeHom
    {M M' MS M'S : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    [AddCommGroup MS] [AddCommGroup M'S] (f : M →ₗ[A] M') (fS : MS →+ M'S)
    (eM : Sa ⊗[A] M →+ MS) (heM : Function.Surjective eM)
    (eM' : Sa ⊗[A] M' →+ M'S) (heM' : Function.Injective eM')
    (hsq : ∀ z, fS (eM z) = eM' (LinearMap.lTensor Sa f z))
    {m' : M'} (hm : ∃ q, fS q = eM' ((1 : Sa) ⊗ₜ[A] m')) :
    m' ∈ LinearMap.range f := by
  obtain ⟨q, hq⟩ := hm
  obtain ⟨z, rfl⟩ := heM q
  exact mem_range_of_one_tmul_mem_range A Sa f ⟨z, heM' ((hsq z).symm.trans hq)⟩

end Module.Descent

namespace Module.BaseChange

variable (A : Type*) [CommRing A] {ιi : Type*} [Finite ιi] (Bi : ιi → Type*)
  [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]

/-- **Joint detection of images by a finite family of base changes.**  Let `bT` be a map of
`A`-modules and let, for each member `i` of a finite family, the base change along `A → Bᵢ` of the
source be surjective onto a module `PW i` and that of the target inject into a module `NW i`, the
two squares commuting.  If the product of the `Bᵢ` is faithfully flat over `A`, then an element of
the target whose image in each `NW i` is a value of `bW i` is itself a value of `bT`.

This is the module-theoretic content of surjectivity on global sections of an epimorphism of
sheaves of modules over an affine base: the family is a covering family of affine objects, the
`Bᵢ` are the rings of functions on its members, and no member need be faithfully flat on its own.
The comparison for the product is assembled from those of the members by
`Module.BaseChange.exists_piAddEquiv`, and the descent is
`Module.Descent.mem_range_of_mem_range_of_baseChangeHom`. -/
theorem mem_range_of_forall_mem_range_of_liftBaseChange
    [Module.FaithfullyFlat A (∀ i, Bi i)]
    {PT NT : Type*} [AddCommGroup PT] [Module A PT] [AddCommGroup NT] [Module A NT]
    {PW NW : ιi → Type*} [∀ i, AddCommGroup (PW i)] [∀ i, Module A (PW i)]
    [∀ i, Module (Bi i) (PW i)] [∀ i, IsScalarTower A (Bi i) (PW i)]
    [∀ i, AddCommGroup (NW i)] [∀ i, Module A (NW i)]
    [∀ i, Module (Bi i) (NW i)] [∀ i, IsScalarTower A (Bi i) (NW i)]
    (bT : PT →ₗ[A] NT) (bW : ∀ i, PW i →ₗ[Bi i] NW i)
    (rP : ∀ i, PT →ₗ[A] PW i) (rN : ∀ i, NT →ₗ[A] NW i)
    (hsq : ∀ (i) (q : PT), rN i (bT q) = bW i (rP i q))
    (hP : ∀ i, Function.Surjective ((rP i).liftBaseChange (Bi i)))
    (hN : ∀ i, Function.Injective ((rN i).liftBaseChange (Bi i)))
    {n : NT} (hn : ∀ i, rN i n ∈ LinearMap.range (bW i)) :
    n ∈ LinearMap.range bT := by
  obtain ⟨EP, hEP⟩ := exists_piAddEquiv A PT Bi (fun i => Bi i ⊗[A] PT) fun _ => AddEquiv.refl _
  obtain ⟨EN, hEN⟩ := exists_piAddEquiv A NT Bi (fun i => Bi i ⊗[A] NT) fun _ => AddEquiv.refl _
  have hEP' : ∀ (s : ∀ i, Bi i) (m : PT) (i : ιi), EP (s ⊗ₜ[A] m) i = s i ⊗ₜ[A] m := hEP
  have hEN' : ∀ (s : ∀ i, Bi i) (m : NT) (i : ιi), EN (s ⊗ₜ[A] m) i = s i ⊗ₜ[A] m := hEN
  let eP : (∀ i, Bi i) ⊗[A] PT →+ (∀ i, PW i) :=
    (AddMonoidHom.piMap fun i => ((rP i).liftBaseChange (Bi i) : _ →+ _)).comp EP.toAddMonoidHom
  let eN : (∀ i, Bi i) ⊗[A] NT →+ (∀ i, NW i) :=
    (AddMonoidHom.piMap fun i => ((rN i).liftBaseChange (Bi i) : _ →+ _)).comp EN.toAddMonoidHom
  let fS : (∀ i, PW i) →+ (∀ i, NW i) := AddMonoidHom.piMap fun i => (bW i : _ →+ _)
  have heP : Function.Surjective eP := fun q => by
    choose z hz using fun i => hP i (q i)
    refine ⟨EP.symm z, funext fun i => ?_⟩
    change (rP i).liftBaseChange (Bi i) (EP (EP.symm z) i) = q i
    rw [EP.apply_symm_apply]
    exact hz i
  have heN : Function.Injective eN := fun z z' hzz' =>
    EN.injective (funext fun i => hN i (congrFun hzz' i))
  have hsqS : ∀ z, fS (eP z) = eN (LinearMap.lTensor (∀ i, Bi i) bT z) := fun z => by
    induction z with
    | add z z' hz hz' =>
      rw [map_add eP, map_add fS, hz, hz', map_add (LinearMap.lTensor (∀ i, Bi i) bT),
        map_add eN]
    | tmul s q =>
      refine funext fun i => ?_
      change bW i ((rP i).liftBaseChange (Bi i) (EP (s ⊗ₜ[A] q) i)) =
        (rN i).liftBaseChange (Bi i) (EN (LinearMap.lTensor (∀ i, Bi i) bT (s ⊗ₜ[A] q)) i)
      rw [hEP' s q i, LinearMap.lTensor_tmul, hEN' s (bT q) i, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, map_smul, hsq i q]
  refine Module.Descent.mem_range_of_mem_range_of_baseChangeHom A (∀ i, Bi i) bT fS eP heP eN heN
    hsqS ?_
  choose q hq using hn
  refine ⟨fun i => q i, funext fun i => ?_⟩
  change bW i (q i) = (rN i).liftBaseChange (Bi i) (EN ((1 : ∀ i, Bi i) ⊗ₜ[A] n) i)
  rw [hEN' (1 : ∀ i, Bi i) n i, LinearMap.liftBaseChange_tmul, Pi.one_apply, one_smul, hq i]

end Module.BaseChange

namespace SheafOfModules

section Generic

universe uC vC rr tt ww

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{rr}}
  {T W : C} {K I : Type ww} {Q P N : SheafOfModules.{max tt rr} R}
  (κ : ∀ _ : K, uliftForPresentation.{uC, vC, rr, rr, tt} (unit R) ⟶ Q)
  (ι : ∀ _ : I, uliftForPresentation.{uC, vC, rr, rr, tt} (unit R) ⟶ P)
  (h : W ⟶ T) (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
  [Module A (Q.val.obj (op T))] [Module A (P.val.obj (op T))] [Module A (N.val.obj (op T))]
  [Module A (Q.val.obj (op W))] [Module Bc (Q.val.obj (op W))]
  [IsScalarTower A Bc (Q.val.obj (op W))]
  [Module A (P.val.obj (op W))] [Module Bc (P.val.obj (op W))]
  [IsScalarTower A Bc (P.val.obj (op W))]
  [Module A (N.val.obj (op W))] [Module Bc (N.val.obj (op W))]
  [IsScalarTower A Bc (N.val.obj (op W))]
  (basQT : Module.Basis K A (Q.val.obj (op T))) (basQW : Module.Basis K Bc (Q.val.obj (op W)))
  (basPT : Module.Basis I A (P.val.obj (op T))) (basPW : Module.Basis I Bc (P.val.obj (op W)))
  (hbasQT : ∀ k, basQT k = tautGen κ k (op T)) (hbasQW : ∀ k, basQW k = tautGen κ k (op W))
  (hbasPT : ∀ i, basPT i = tautGen ι i (op T)) (hbasPW : ∀ i, basPW i = tautGen ι i (op W))
  (rQ : Q.val.obj (op T) →ₗ[A] Q.val.obj (op W)) (hrQ : ∀ y, rQ y = Q.val.restrictₛₗ h.op y)
  (rP : P.val.obj (op T) →ₗ[A] P.val.obj (op W)) (hrP : ∀ y, rP y = P.val.restrictₛₗ h.op y)
  (rN : N.val.obj (op T) →ₗ[A] N.val.obj (op W)) (hrN : ∀ y, rN y = N.val.restrictₛₗ h.op y)

include hbasQT hbasQW hbasPT hbasPW hrQ hrP hrN in
/-- **The sections of a presented sheaf of modules over a covering object are the base change of
its sections over the base, in the form of the canonical comparison.**  This is
`SheafOfModules.exists_baseChangeEquiv_of_exact_sections` with the conclusion named rather than
existentially quantified: what is asserted is bijectivity of the base change of the given
restriction map `rN` itself, which is what the two descent statements of this file consume — an
existentially quantified equivalence cannot be handed on to a hypothesis speaking of the same
map.

The hypotheses are those of that statement: the two coproducts of the presentation have the
tautological generators as bases of their sections over both objects, the presenting morphism is
surjective on the sections over both, it kills the composite with `a` over the base, and over the
covering object a section it kills is a value of `a`.  The two commuting squares are the
naturality of `a` and of `b`. -/
theorem bijective_liftBaseChange_of_exact_sections (a : Q ⟶ P) (b : P ⟶ N)
    (aT : Q.val.obj (op T) →ₗ[A] P.val.obj (op T)) (haT : ∀ q, aT q = a.val.app (op T) q)
    (bT : P.val.obj (op T) →ₗ[A] N.val.obj (op T)) (hbT : ∀ q, bT q = b.val.app (op T) q)
    (aW : Q.val.obj (op W) →ₗ[Bc] P.val.obj (op W)) (haW : ∀ q, aW q = a.val.app (op W) q)
    (bW : P.val.obj (op W) →ₗ[Bc] N.val.obj (op W)) (hbW : ∀ q, bW q = b.val.app (op W) q)
    (hab : ∀ q, b.val.app (op T) (a.val.app (op T) q) = 0)
    (hsurjT : Function.Surjective (b.val.app (op T)))
    (hsurjW : Function.Surjective (b.val.app (op W)))
    (hkerW : ∀ y, b.val.app (op W) y = 0 → y ∈ LinearMap.range (a.val.app (op W)).hom) :
    Function.Bijective (rN.liftBaseChange Bc) := by
  refine Module.BaseChange.bijective_liftBaseChange_of_presentation aT bT aW bW rQ rP rN
    (fun q => ?_) (fun q => ?_)
    (bijective_liftBaseChange_of_tautBasis κ h A Bc basQT basQW hbasQT hbasQW rQ hrQ)
    (bijective_liftBaseChange_of_tautBasis ι h A Bc basPT basPW hbasPT hbasPW rP hrP)
    (fun n => ?_) (fun n => ?_) (fun q => ?_) fun q hq => ?_
  · rw [haT, hrP, haW, hrQ]
    exact (PresheafOfModules.naturality_apply a.val h.op q).symm
  · rw [hbT, hrN, hbW, hrP]
    exact (PresheafOfModules.naturality_apply b.val h.op q).symm
  · obtain ⟨q, hq⟩ := hsurjT n
    exact ⟨q, by rw [hbT]; exact hq⟩
  · obtain ⟨q, hq⟩ := hsurjW n
    exact ⟨q, by rw [hbW]; exact hq⟩
  · rw [hbT, haT]
    exact hab q
  · obtain ⟨y, hy⟩ := hkerW q (by rw [← hbW]; exact hq)
    exact ⟨y, by rw [haW]; exact hy⟩

end Generic

section Kernel

universe uK vK rK mK

variable {C : Type uK} [Category.{vK} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{rK}}
  {P N Z : SheafOfModules.{mK} R} {b : P ⟶ N} {k : Z ⟶ P} {hk : k ≫ b = 0}

/-- **A kernel of a morphism of sheaves of modules is a kernel on the sections over every
object.**  Evaluation at an object preserves finite limits
(`SheafOfModules.Finite.evaluationPreservesFiniteLimits`), so it carries a limit kernel fork to a
limit kernel fork of modules, whose inclusion is a monomorphism, that is, injective.

The kernel is taken as a limit fork rather than as `CategoryTheory.Limits.kernel` because that is
the form in which `SheafOfModules.HasGeneratedRelations` quantifies over it. -/
theorem injective_val_app_of_isLimit_kernelFork (hZ : IsLimit (KernelFork.ofι k hk)) (X : Cᵒᵖ) :
    Function.Injective (k.val.app X) := by
  have _ : (evaluation R X).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact (ModuleCat.mono_iff_injective _).1
    (mono_of_isLimit_fork (KernelFork.mapIsLimit _ hZ (evaluation R X)))

/-- **A section killed by a morphism of sheaves of modules is a value of its kernel inclusion.**
The companion of `SheafOfModules.injective_val_app_of_isLimit_kernelFork`: evaluation at an
object carries the limit kernel fork to one of modules, where the kernel inclusion is exact. -/
theorem mem_range_val_app_of_isLimit_kernelFork (hZ : IsLimit (KernelFork.ofι k hk)) (X : Cᵒᵖ)
    {q : P.val.obj X} (hq : b.val.app X q = 0) :
    q ∈ LinearMap.range (k.val.app X).hom := by
  have _ : (evaluation R X).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have hz : (evaluation R X).map k ≫ (evaluation R X).map b = 0 := by
    rw [← Functor.map_comp, hk, Functor.map_zero]
  have hex := (ShortComplex.mk _ _ hz).exact_of_f_is_kernel
    (KernelFork.mapIsLimit _ hZ (evaluation R X))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  exact hex q hq

end Kernel

end SheafOfModules

end
