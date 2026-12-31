/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/FiberSupportDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraDictionary
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraDictionaryAt
public import SchemeTheory.MorphismsOfSchemes.Support.AffineFiber

/-!
# The support of the fibre in a one-step dévissage in terms of rings and modules

A one-step dévissage at `x` requires that `x` lies in the support of the module on its fibre, and
that this support has its maximal dimension at `x`. These conditions are translated into conditions
on the support of the module of global sections over the ring of the smooth scheme.

## Main results

* `AlgebraicGeometry.OneStepDevissage.relativeDimension_eq_topologicalKrullDim_supp`: the relative
  dimension of the ring of the smooth scheme is the dimension of the support on the fibre
* `AlgebraicGeometry.OneStepDevissage.mem_fiberSupport_lowerPrime`,
  `AlgebraicGeometry.OneStepDevissage.topologicalKrullDimAt_fiberSupport_lowerPrime`: the prime
  ideal of `y` lies in the support over the prime of the base, with the local dimension of the
  support at `x`
* `AlgebraicGeometry.OneStepDevissageAt.lowerPrime_mem_fiberSupport`,
  `AlgebraicGeometry.OneStepDevissageAt.relativeDimension_eq_support`: the same for the module over
  the fibre ring

## References

* [Stacks Project, Tag 05H5](https://stacks.math.columbia.edu/tag/05H5)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace TensorProduct

universe u

namespace AlgebraicGeometry

namespace OneStepDevissage

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]

/-- The ring of the closed subscheme of a one-step dévissage, as an algebra over that of the smooth
scheme. It is reducible, since it is used as an instance. -/
abbrev algebraFinite {s : S} (D : OneStepDevissage f F s) :
    Algebra Γ(D.Y, ⊤) Γ(D.Z, ⊤) := D.π.appTop.hom.toAlgebra

/-- The ring of the closed subscheme of a one-step dévissage, as an algebra over that of `X`. It is
reducible, since it is used as an instance. -/
abbrev algebraClosedImmersion {s : S} (D : OneStepDevissage f F s) :
    Algebra Γ(X, ⊤) Γ(D.Z, ⊤) := D.i.appTop.hom.toAlgebra

/-- Every fibre of the smooth scheme of a one-step dévissage over the base has the dimension of the
support of the module on the fibre over `s`. -/
theorem topologicalKrullDim_fiber_eq_topologicalKrullDim_supp {s : S}
    (D : OneStepDevissage f F s) (p : PrimeSpectrum Γ(S, ⊤)) :
    letI := D.algebraSmooth
    topologicalKrullDim ↥(PrimeSpectrum.comap (algebraMap Γ(S, ⊤) Γ(D.Y, ⊤)) ⁻¹' {p}) =
      topologicalKrullDim (SheafOfModules.supp
        ((Scheme.Modules.pullback (f.fiberι s)).obj F)) := by
  let _ := D.affine_S
  let _ := D.affine_Y
  let _ := D.algebraSmooth
  have hsp : S.isoSpec.hom (S.isoSpec.inv p) = p :=
    (Scheme.homeoOfIso S.isoSpec).apply_symm_apply p
  exact (D.g.topologicalKrullDim_fiber_eq (RingHom.algebraMap_toAlgebra _)
    (S.isoSpec.inv p) p.asIdeal (congrArg PrimeSpectrum.asIdeal hsp)).symm.trans
    (D.fiber_dimension _)

/-- The relative dimension of the ring of the smooth scheme over that of the base is the dimension
of the support of the module on the fibre over `s`. -/
theorem relativeDimension_eq_topologicalKrullDim_supp {s : S}
    (D : OneStepDevissage f F s) :
    letI := D.algebraSmooth
    Algebra.relativeDimension Γ(S, ⊤) Γ(D.Y, ⊤) =
      topologicalKrullDim (SheafOfModules.supp
        ((Scheme.Modules.pullback (f.fiberι s)).obj F)) := by
  let _ := D.affine_S
  let _ := D.affine_Y
  let _ := D.algebraSmooth
  exact @Algebra.relativeDimension_eq_of_forall_topologicalKrullDim_fiber Γ(S, ⊤) Γ(D.Y, ⊤)
    _ _ _ ⟨S.isoSpec.hom s⟩ _ (fun p => D.topologicalKrullDim_fiber_eq_topologicalKrullDim_supp p)

/-- The global sections of the module of a one-step dévissage are finite over the ring of the smooth
scheme. -/
private theorem finite_sections_smooth {s : S} (D : OneStepDevissage f F s) :
    letI : Module Γ(D.Y, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.π.appTop.hom
    Module.Finite Γ(D.Y, ⊤) Γ(D.G, ⊤) := by
  let _ := D.algebraFinite
  let _ : Module Γ(D.Y, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.π.appTop.hom
  have : IsScalarTower Γ(D.Y, ⊤) Γ(D.Z, ⊤) Γ(D.G, ⊤) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Γ(D.Y, ⊤) Γ(D.Z, ⊤) := D.finite_π_appTop
  exact Module.Finite.trans Γ(D.Z, ⊤) Γ(D.G, ⊤)

/-- Let `h : Z ⟶ W` be a finite morphism of affine schemes over a ring `R` and `G` a module on `Z`
of finite type. If the prime ideal of `z` lies in the support of `Γ(G, ⊤)` over the prime `r` of
`R`, then so does that of `h z`; if `z` is the only point over `h z`, the local dimensions are
equal. -/
private theorem exists_mem_fiberSupport_of_finite {Z W : Scheme.{u}} [IsAffine Z] [IsAffine W]
    (h : Z ⟶ W) (hfin : h.appTop.hom.Finite) (G : Z.Modules) [Module.Finite Γ(Z, ⊤) Γ(G, ⊤)]
    {R : Type u} [CommRing R] [Algebra R Γ(W, ⊤)] [Algebra R Γ(Z, ⊤)]
    (htower : ∀ a, algebraMap R Γ(Z, ⊤) a = h.appTop.hom (algebraMap R Γ(W, ⊤) a))
    (r : Ideal R) [r.IsPrime] (z : Z) (w : W) (hzw : h z = w)
    (hz : (Z.isoSpec.hom z : PrimeSpectrum Γ(Z, ⊤)) ∈ Module.fiberSupport R Γ(Z, ⊤) Γ(G, ⊤) r) :
    letI : Module Γ(W, ⊤) Γ(G, ⊤) := Module.compHom Γ(G, ⊤) h.appTop.hom
    ∃ hw : (W.isoSpec.hom w : PrimeSpectrum Γ(W, ⊤)) ∈ Module.fiberSupport R Γ(W, ⊤) Γ(G, ⊤) r,
      h ⁻¹' {w} = {z} →
        topologicalKrullDimAt ↥(Module.fiberSupport R Γ(W, ⊤) Γ(G, ⊤) r) ⟨_, hw⟩ =
          topologicalKrullDimAt ↥(Module.fiberSupport R Γ(Z, ⊤) Γ(G, ⊤) r) ⟨_, hz⟩ := by
  let _ := h.appTop.hom.toAlgebra
  let _ : Module Γ(W, ⊤) Γ(G, ⊤) := Module.compHom Γ(G, ⊤) h.appTop.hom
  have : IsScalarTower R Γ(W, ⊤) Γ(Z, ⊤) := .of_algebraMap_eq htower
  have : IsScalarTower Γ(W, ⊤) Γ(Z, ⊤) Γ(G, ⊤) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite Γ(W, ⊤) Γ(Z, ⊤) := hfin
  have : Module.Finite Γ(W, ⊤) Γ(G, ⊤) := Module.Finite.trans Γ(Z, ⊤) Γ(G, ⊤)
  have : Algebra.IsIntegral Γ(W, ⊤) Γ(Z, ⊤) := Algebra.IsIntegral.of_finite _ _
  have hp := (Z.isoSpec.hom z).isPrime
  have hq := (W.isoSpec.hom w).isPrime
  have hc : PrimeSpectrum.comap (algebraMap Γ(W, ⊤) Γ(Z, ⊤)) (Z.isoSpec.hom z) =
      W.isoSpec.hom w :=
    PrimeSpectrum.ext (comap_asIdeal_isoSpec_hom h z w hzw _ rfl _ rfl)
  refine ⟨hc ▸ Module.comap_mem_fiberSupport_of_mem r hz, fun hfib => ?_⟩
  refine (Module.topologicalKrullDimAt_fiberSupport_eq_of_isIntegral r hc (fun p hpw => ?_) hz
    _).symm
  have := p.isPrime
  exact PrimeSpectrum.ext (eq_of_comap_asIdeal_isoSpec_hom_eq h z w hfib _ rfl _ rfl p.asIdeal
    (congrArg PrimeSpectrum.asIdeal hpw))

/-- For a point `x` of the support on its fibre, the prime ideal of `x` lies in the support of the
global sections of the module on the closed subscheme over the prime `r` of the base, with the same
local dimension. -/
private theorem exists_mem_fiberSupport_source (D : OneStepDevissage f F (f x))
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.affine_S; (S.isoSpec.hom (f x)).asIdeal = r) :
    letI := D.affine_X
    letI := algebraSource (f := f)
    letI : Module Γ(X, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.i.appTop.hom
    ∃ hp : (X.isoSpec.hom x : PrimeSpectrum Γ(X, ⊤)) ∈
        Module.fiberSupport Γ(S, ⊤) Γ(X, ⊤) Γ(D.G, ⊤) r,
      topologicalKrullDimAt ↥(Module.fiberSupport Γ(S, ⊤) Γ(X, ⊤) Γ(D.G, ⊤) r) ⟨_, hp⟩ =
        topologicalKrullDimAt ↥(SheafOfModules.supp
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) ⟨f.asFiber x, hx⟩ := by
  let _ := D.affine_X
  let _ := D.affine_S
  let _ := algebraSource (f := f)
  let _ : Module Γ(X, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.i.appTop.hom
  have : Module.Finite Γ(X, ⊤) Γ(F, ⊤) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  have hxF : x ∈ SheafOfModules.supp F := by
    rw [DCAG.Modules.supp_pullback] at hx
    simpa using hx
  have hpF : (X.isoSpec.hom x : PrimeSpectrum Γ(X, ⊤)) ∈
      Module.fiberSupport Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) r :=
    ⟨(mem_support_sections_iff_mem_supp_top F x).2 hxF,
      (comap_algebraMap_isoSpec_hom f (RingHom.algebraMap_toAlgebra _) x).trans
        (PrimeSpectrum.ext hr)⟩
  have hFG : Module.fiberSupport Γ(S, ⊤) Γ(X, ⊤) Γ(D.G, ⊤) r =
      Module.fiberSupport Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) r :=
    (Module.fiberSupport_congr Γ(S, ⊤) Γ(X, ⊤) Γ(F, ⊤) r
      (show Γ(F, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(D.G, ⊤) from D.closedSectionsLinearEquiv)).symm
  have := (X.isoSpec.hom x).isPrime
  exact ⟨hFG ▸ hpF, (topologicalKrullDimAt_eq_of_homeomorph (Homeomorph.setCongr hFG)
    ⟨_, hFG ▸ hpF⟩).trans (topologicalKrullDimAt_supp_fiber f F (RingHom.algebraMap_toAlgebra _) x
      hx
      r hr (X.isoSpec.hom x).asIdeal rfl hpF).symm⟩

variable (D : OneStepDevissage f F (f x)) (z : D.Z) (y : D.Y)

/-- The prime ideal of `y` lies in the support of the global sections over the prime of the base. If
`z` is the only point over `y`, then the local dimension is that of the support on the fibre at `x`.
-/
private theorem mem_and_topologicalKrullDimAt_fiberSupport_lowerPrime (hiz : D.i z = x)
    (hπz : D.π z = y)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.affine_S; (S.isoSpec.hom (f x)).asIdeal = r)
    (qY : Ideal Γ(D.Y, ⊤)) [hqYp : qY.IsPrime]
    (hqY : letI := D.affine_Y; (D.Y.isoSpec.hom y).asIdeal = qY) :
    letI := D.algebraSmooth
    letI : Module Γ(D.Y, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.π.appTop.hom
    ∃ hmem : (⟨qY, hqYp⟩ : PrimeSpectrum Γ(D.Y, ⊤)) ∈
        Module.fiberSupport Γ(S, ⊤) Γ(D.Y, ⊤) Γ(D.G, ⊤) r,
      D.π ⁻¹' {y} = {z} →
        topologicalKrullDimAt ↥(Module.fiberSupport Γ(S, ⊤) Γ(D.Y, ⊤) Γ(D.G, ⊤) r)
            ⟨⟨qY, hqYp⟩, hmem⟩ =
          topologicalKrullDimAt ↥(SheafOfModules.supp
            ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) ⟨f.asFiber x, hx⟩ := by
  let _ := D.affine_X
  let _ := D.affine_S
  let _ := D.affine_Y
  let _ := D.affine_Z
  let _ := algebraSource (f := f)
  let _ := D.algebraClosed
  let _ := D.algebraSmooth
  let _ := D.algebraClosedImmersion
  let _ : Module Γ(X, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.i.appTop.hom
  have : IsScalarTower Γ(S, ⊤) Γ(X, ⊤) Γ(D.Z, ⊤) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(X, ⊤) Γ(D.Z, ⊤) Γ(D.G, ⊤) := .of_algebraMap_smul fun _ _ => rfl
  have := (D.Z.isoSpec.hom z).isPrime
  have := (X.isoSpec.hom x).isPrime
  subst hqY
  obtain ⟨hp, hdim⟩ := D.exists_mem_fiberSupport_source hx r hr
  have hz : (D.Z.isoSpec.hom z : PrimeSpectrum Γ(D.Z, ⊤)) ∈
      Module.fiberSupport Γ(S, ⊤) Γ(D.Z, ⊤) Γ(D.G, ⊤) r := by
    have : Module.Finite Γ(X, ⊤) Γ(D.Z, ⊤) :=
      .of_surjective (Algebra.linearMap Γ(X, ⊤) Γ(D.Z, ⊤)) D.surjective_i_appTop
    have : Module.Finite Γ(X, ⊤) Γ(D.G, ⊤) := .trans Γ(D.Z, ⊤) Γ(D.G, ⊤)
    exact Module.mem_fiberSupport_of_comap_mem_fiberSupport_of_surjective D.surjective_i_appTop r
      ((PrimeSpectrum.ext (comap_asIdeal_isoSpec_hom D.i z x hiz _ rfl _ rfl) :
        PrimeSpectrum.comap _ (D.Z.isoSpec.hom z) = X.isoSpec.hom x) ▸ hp)
  obtain ⟨_, hX⟩ := exists_mem_fiberSupport_of_finite (R := Γ(S, ⊤)) D.i
    (RingHom.Finite.of_surjective _ D.surjective_i_appTop) D.G (fun _ => rfl) r z x hiz hz
  obtain ⟨hy, hY⟩ := exists_mem_fiberSupport_of_finite D.π D.finite_π_appTop D.G
    (fun a => congrArg (fun φ : Γ(S, ⊤) ⟶ Γ(D.Z, ⊤) => φ.hom a) D.appTop_over_base) r z y hπz hz
  have := D.closed_immersion
  have hfib' : D.i ⁻¹' {x} = {z} := Set.ext fun w ↦ D.i.isClosedEmbedding.injective.eq_iff' hiz
  exact ⟨hy, fun hfib ↦ (hY hfib).trans ((hX hfib').symm.trans hdim)⟩

/-- The prime ideal of `y` lies in the support of the global sections over the prime of the base. -/
theorem mem_fiberSupport_lowerPrime (hiz : D.i z = x) (hπz : D.π z = y)
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.affine_S; (S.isoSpec.hom (f x)).asIdeal = r)
    (qY : Ideal Γ(D.Y, ⊤)) [hqYp : qY.IsPrime]
    (hqY : letI := D.affine_Y; (D.Y.isoSpec.hom y).asIdeal = qY) :
    letI := D.algebraSmooth
    letI : Module Γ(D.Y, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.π.appTop.hom
    (⟨qY, hqYp⟩ : PrimeSpectrum Γ(D.Y, ⊤)) ∈
      Module.fiberSupport Γ(S, ⊤) Γ(D.Y, ⊤) Γ(D.G, ⊤) r :=
  (mem_and_topologicalKrullDimAt_fiberSupport_lowerPrime D z y hiz hπz hx r hr qY
    hqY).elim fun hmem _ => hmem

/-- If `z` is the only point over `y`, then the support of the global sections over the prime of the
base has at the prime ideal of `y` the local dimension of the support on the fibre at `x`. -/
theorem topologicalKrullDimAt_fiberSupport_lowerPrime (hiz : D.i z = x) (hπz : D.π z = y)
    (hfib : D.π ⁻¹' {y} = {z})
    (hx : f.asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.affine_S; (S.isoSpec.hom (f x)).asIdeal = r)
    (qY : Ideal Γ(D.Y, ⊤)) [hqYp : qY.IsPrime]
    (hqY : letI := D.affine_Y; (D.Y.isoSpec.hom y).asIdeal = qY)
    (hmem : letI := D.algebraSmooth
      letI : Module Γ(D.Y, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.π.appTop.hom
      (⟨qY, hqYp⟩ : PrimeSpectrum Γ(D.Y, ⊤)) ∈
        Module.fiberSupport Γ(S, ⊤) Γ(D.Y, ⊤) Γ(D.G, ⊤) r) :
    letI := D.algebraSmooth
    letI : Module Γ(D.Y, ⊤) Γ(D.G, ⊤) := Module.compHom Γ(D.G, ⊤) D.π.appTop.hom
    topologicalKrullDimAt ↥(Module.fiberSupport Γ(S, ⊤) Γ(D.Y, ⊤) Γ(D.G, ⊤) r)
          ⟨⟨qY, hqYp⟩, hmem⟩ =
      topologicalKrullDimAt ↥(SheafOfModules.supp
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) ⟨f.asFiber x, hx⟩ :=
  (mem_and_topologicalKrullDimAt_fiberSupport_lowerPrime D z y hiz hπz hx r hr qY
    hqY).elim fun _ h => h hfib

end OneStepDevissage

namespace OneStepDevissageAt

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]

/-- The prime ideal of `y`, as a point of the fibre ring, lies in the support of the global sections
over the fibre ring. -/
theorem lowerPrime_mem_fiberSupport (D : OneStepDevissageAt f F x)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.toOneStepDevissage.affine_S
      (S.isoSpec.hom (f x)).asIdeal = r)
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [hqYp : qY.IsPrime]
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY)
    (hover : letI := D.toOneStepDevissage.algebraSmooth
      qY.LiesOver r) :
    letI := D.toOneStepDevissage.algebraSmooth
    letI : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
      Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
    letI : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
      Algebra.TensorProduct.rightAlgebra
    (PrimeSpectrum.primesOverOrderIsoFiber Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) r
        ⟨qY, hqYp, hover⟩) ∈
      Module.support (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤))
        (TensorProduct Γ(D.toOneStepDevissage.Y, ⊤)
          (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) Γ(D.toOneStepDevissage.G, ⊤)) := by
  let _ := D.toOneStepDevissage.affine_Y
  let _ := D.toOneStepDevissage.algebraSmooth
  let _ : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
    Algebra.TensorProduct.rightAlgebra
  let _ : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
    Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
  have := D.toOneStepDevissage.finite_sections_smooth
  exact (Module.primesOverOrderIsoFiber_mem_support_iff Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤)
      Γ(D.toOneStepDevissage.G, ⊤) r qY hover).2
    (D.toOneStepDevissage.mem_fiberSupport_lowerPrime D.z D.y D.i_z D.π_z
      D.mem_fiber_support r hr qY hqY).1

/-- The dimension of the support on the fibre is the local dimension of the support over the fibre
ring at the prime ideal of `y`. -/
theorem topologicalKrullDim_supp_eq_support (D : OneStepDevissageAt f F x)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.toOneStepDevissage.affine_S
      (S.isoSpec.hom (f x)).asIdeal = r)
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [hqYp : qY.IsPrime]
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY)
    (hover : letI := D.toOneStepDevissage.algebraSmooth
      qY.LiesOver r)
    (hmem : letI := D.toOneStepDevissage.algebraSmooth
      letI : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
        Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
      letI : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
        Algebra.TensorProduct.rightAlgebra
      (PrimeSpectrum.primesOverOrderIsoFiber Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) r
          ⟨qY, hqYp, hover⟩) ∈
        Module.support (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤))
          (TensorProduct Γ(D.toOneStepDevissage.Y, ⊤)
            (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) Γ(D.toOneStepDevissage.G, ⊤))) :
    letI := D.toOneStepDevissage.algebraSmooth
    letI : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
      Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
    letI : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
      Algebra.TensorProduct.rightAlgebra
    topologicalKrullDim (SheafOfModules.supp
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) =
      topologicalKrullDimAt
        ↥(Module.support (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤))
          (TensorProduct Γ(D.toOneStepDevissage.Y, ⊤)
            (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) Γ(D.toOneStepDevissage.G, ⊤)))
        ⟨PrimeSpectrum.primesOverOrderIsoFiber Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) r
            ⟨qY, hqYp, hover⟩, hmem⟩ := by
  let _ := D.toOneStepDevissage.affine_Y
  let _ := D.toOneStepDevissage.algebraSmooth
  let _ : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
    Algebra.TensorProduct.rightAlgebra
  let _ : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
    Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
  have := D.toOneStepDevissage.finite_sections_smooth
  have hmemY := (D.toOneStepDevissage.mem_fiberSupport_lowerPrime D.z D.y D.i_z D.π_z
    D.mem_fiber_support r hr qY hqY)
  calc topologicalKrullDim (SheafOfModules.supp
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
      = topologicalKrullDimAt (SheafOfModules.supp
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F))
          ⟨f.asFiber x, D.mem_fiber_support⟩ := D.dimension.symm
    _ = topologicalKrullDimAt ↥(Module.fiberSupport Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤)
          Γ(D.toOneStepDevissage.G, ⊤) r) ⟨⟨qY, hqYp⟩, hmemY⟩ :=
        (D.toOneStepDevissage.topologicalKrullDimAt_fiberSupport_lowerPrime D.z D.y D.i_z
          D.π_z D.fiber_eq_singleton D.mem_fiber_support r hr qY hqY hmemY).symm
    _ = topologicalKrullDimAt
          ↥(Module.support (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤))
            (TensorProduct Γ(D.toOneStepDevissage.Y, ⊤)
              (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) Γ(D.toOneStepDevissage.G, ⊤)))
          ⟨PrimeSpectrum.primesOverOrderIsoFiber Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) r
            ⟨qY, hqYp, hover⟩, hmem⟩ := by
        refine Eq.symm ((Module.topologicalKrullDimAt_support_fiber Γ(S, ⊤)
          Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) r hmem).trans ?_)
        exact congrArg _ (Subtype.ext (PrimeSpectrum.comap_primesOverOrderIsoFiber Γ(S, ⊤)
          Γ(D.toOneStepDevissage.Y, ⊤) r qY hover))

/-- The relative dimension of the ring of the smooth scheme is the local dimension of the support
over the fibre ring at the prime ideal of `y` ([Stacks, Tag 05HZ], (4)). -/
theorem relativeDimension_eq_support (D : OneStepDevissageAt f F x)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime]
    (hr : letI := D.toOneStepDevissage.affine_S
      (S.isoSpec.hom (f x)).asIdeal = r)
    (qY : Ideal Γ(D.toOneStepDevissage.Y, ⊤)) [hqYp : qY.IsPrime]
    (hqY : letI := D.toOneStepDevissage.affine_Y
      (D.toOneStepDevissage.Y.isoSpec.hom D.y).asIdeal = qY)
    (hover : letI := D.toOneStepDevissage.algebraSmooth
      qY.LiesOver r)
    (hmem : letI := D.toOneStepDevissage.algebraSmooth
      letI : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
        Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
      letI : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
        Algebra.TensorProduct.rightAlgebra
      (PrimeSpectrum.primesOverOrderIsoFiber Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) r
          ⟨qY, hqYp, hover⟩) ∈
        Module.support (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤))
          (TensorProduct Γ(D.toOneStepDevissage.Y, ⊤)
            (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) Γ(D.toOneStepDevissage.G, ⊤))) :
    letI := D.toOneStepDevissage.algebraSmooth
    letI : Module Γ(D.toOneStepDevissage.Y, ⊤) Γ(D.toOneStepDevissage.G, ⊤) :=
      Module.compHom Γ(D.toOneStepDevissage.G, ⊤) D.toOneStepDevissage.π.appTop.hom
    letI : Algebra Γ(D.toOneStepDevissage.Y, ⊤) (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) :=
      Algebra.TensorProduct.rightAlgebra
    Algebra.relativeDimension Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) =
      topologicalKrullDimAt
        ↥(Module.support (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤))
          (TensorProduct Γ(D.toOneStepDevissage.Y, ⊤)
            (r.Fiber Γ(D.toOneStepDevissage.Y, ⊤)) Γ(D.toOneStepDevissage.G, ⊤)))
        ⟨PrimeSpectrum.primesOverOrderIsoFiber Γ(S, ⊤) Γ(D.toOneStepDevissage.Y, ⊤) r
            ⟨qY, hqYp, hover⟩, hmem⟩ :=
  (D.toOneStepDevissage.relativeDimension_eq_topologicalKrullDim_supp).trans
    (D.topologicalKrullDim_supp_eq_support r hr qY hqY hover hmem)

end OneStepDevissageAt

end AlgebraicGeometry

end
