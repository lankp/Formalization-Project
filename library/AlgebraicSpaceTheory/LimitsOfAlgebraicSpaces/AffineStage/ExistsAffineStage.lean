/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineStage/ExistsAffineStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStage.ChartPresentation

/-!
# An affine limit of algebraic spaces has an affine stage

Stacks 07SQ, over a terminal base, over an arbitrary base and for an index set in an arbitrary
universe, and Stacks 0A0R.
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace DescentSituation

section ChartModels

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS hZ I)

/-! ### Stacks 07SQ -/

/-- **Stacks 07SQ over a terminal base scheme.** In the situation of Stacks 084R over a terminal
base, if the limit `X` of the inverse system is an affine algebraic space then so is some stage
`X_i` with `i` at or beyond the distinguished index. The hypothesis on the base is removed in
`AlgebraicGeometry.Space.DescentSituation.exists_isAffineSpace_system_obj`, the form the source
states and the one carrying the tag.

The proof follows the source. An affine étale surjective chart `U₀ ⟶ X₀` of the distinguished
stage base changes to a system of affine charts `U_i` with limit `U`, which is an affine étale
surjective chart of `X`; so `Γ(U, 𝒪_U)` is an étale algebra with surjective spectrum over a
`u`-model `A` of `Γ(X, 𝒪_X)`
(`AlgebraicGeometry.Space.etale_globalFunctionsChartRestriction`). The ring of global functions
of the limit is the filtered colimit of those of the stages — Stacks 07SI for the structure
sheaf — so the commutative-algebra core
`MvPolynomial.exists_ge_etale_surjective_quotient_of_directed` presents that algebra by a square
family `q` of polynomials over the model `A_j` of a stage, étale and surjective there, whose base
change to `A` presents `Γ(U, 𝒪_U)`. Its coordinates are regular functions on `U`, and they and
the relations they satisfy descend to a stage `m ≥ j`
(`AlgebraicGeometry.Space.DescentSituation.exists_ge_eval₂_map_eq_zero`). That is the data of
display 70.5.10.1 at `m`, and
`AlgebraicGeometry.Space.DescentSituation.exists_isAffineSpace_system_obj_of_presentation`
concludes. -/
theorem exists_isAffineSpace_system_obj_of_isTerminal (hterminal : IsTerminal S)
    (hI : #I < B.cutoff.ord.cof) (hX : IsAffineSpace B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAffineSpace B S hS (D.system.obj (op i)) := by
  classical
  have : Nonempty I := ⟨D.base⟩
  have : IsDirectedOrder I := inferInstance
  obtain ⟨U₀, chart, hU₀, hchartS, hchartE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS
      (D.system.obj (op D.base)) (D.algebraicSpace D.base)).mp (D.quasiCompact D.base)
  have hchart : IsEtaleChart B S hS (D.system.obj (op D.base)) (CostructuredArrow.mk chart) :=
    (isEtale_iff_presheaf_of_yoneda B S hS chart).mp hchartE
  have hchartSurj : IsSurjective B S hS chart :=
    isSurjective_of_presheafSurjective B S hS chart hchartS
  set C := D.toLimitSituation.chartSystem ⟨U₀, hU₀⟩ chart with hCdef
  set L := D.toLimitSituation.chartLimitBridge ⟨U₀, hU₀⟩ chart hI with hLdef
  -- the global functions of the limit chart are an étale algebra with surjective spectrum
  obtain ⟨hEt, hSu⟩ := etale_globalFunctionsChartRestriction B S hS hterminal
    D.limitSpace (canonicalGlobalFunctionsModel B S hS D.limitSpace) hX
    (D.toLimitSituation.limitEtaleChart C L hchart) L.isAffine_pt
    (D.toLimitSituation.isSurjective_limitEtaleChart C L hchart hchartSurj)
  have hEt' : RingHom.Etale (D.limitChartHom C hchart L) := hEt
  have hSu' : Function.Surjective (PrimeSpectrum.comap (D.limitChartHom C hchart L)) := hSu
  let : Algebra (globalFunctionsModel B S hS D.limitSpace)
      (Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) : Type u) :=
    (D.limitChartHom C hchart L).toAlgebra
  have : Algebra.Etale (globalFunctionsModel B S hS D.limitSpace)
      (Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) : Type u) := hEt'
  have hds := D.directedSystem_modelTransition
  have hmodel := D.isStagesColimit_modelProjection hI
  -- the commutative-algebra core presents it over a stage
  obtain ⟨n, j, hj, q, hqE, hqS, ⟨ealg⟩⟩ :=
    MvPolynomial.exists_ge_etale_surjective_quotient_of_directed hmodel.hφ hmodel.hsurj
      hmodel.hzero (Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) : Type u)
      hSu' D.base
  set x := fun k => ealg.symm (Ideal.Quotient.mk
    (Ideal.span (Set.range fun k => MvPolynomial.map (D.modelProjection j) (q k)))
    (MvPolynomial.X k)) with hx
  have hrelLim : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) x
      (MvPolynomial.map (D.modelProjection j) (q l)) = 0 := fun l =>
    eval₂_mk_X_eq_zero _ ealg l
  -- the coordinates and the relations descend to a stage
  obtain ⟨m, hm, y, hyt, hyrel⟩ :=
    D.exists_ge_eval₂_map_eq_zero C hchart L hI ⟨j, hj⟩ q x hrelLim
  have hrelGlim : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) x
      ((fun k => MvPolynomial.map (D.modelProjection m.1)
        (MvPolynomial.map (D.modelTransition j m.1 hm) (q k))) l) = 0 := by
    intro l
    change MvPolynomial.eval₂ _ _ (MvPolynomial.map (D.modelProjection m.1)
      (MvPolynomial.map (D.modelTransition j m.1 hm) (q l))) = 0
    rw [MvPolynomial.map_map_eq_of_comp hmodel.hφ hm (q l)]
    exact hrelLim l
  obtain ⟨i, hi, hiaff⟩ := D.exists_isAffineSpace_system_obj_of_presentation C hchart L
    hterminal hchartSurj hI hX m
    (fun k => MvPolynomial.map (D.modelTransition j m.1 hm) (q k)) y hyrel
    x hyt hrelGlim
    (bijective_coordinateHom_of_algEquiv ealg
      (funext fun k => (MvPolynomial.map_map_eq_of_comp hmodel.hφ hm (q k)).symm) _
      (fun _ => rfl) hrelGlim)
    (etale_presentationAlgebra_map_of_le
      (f := fun a b (h : a ≤ b) => D.modelTransition a b h) (show j ≤ m.1 from hm) q hqE)
    (surjective_comap_presentationStructureHom_map (D.modelTransition j m.1 hm) q hqS)
  exact ⟨i, m.2.trans hi, hiaff⟩

/-- **Stacks 07SQ.** In the situation of Stacks 084R, over an arbitrary base scheme, if the limit
`X` of the inverse system is an affine algebraic space then so is some stage `X_i` with `i` at or
beyond the distinguished index.

Affineness of an algebraic space is the absolute notion, taken over the terminal scheme, so the
whole descent may be read there: the relocalization along `S ⟶ Spec ℤ` carries the descent
situation over `S` to one over the terminal scheme, which is where the identification of an
affine algebraic space with the spectrum of its global functions is available, and affineness of
a presheaf and of its view over the terminal scheme are the same condition. This is the same
passage as for Stacks 084T,
`AlgebraicGeometry.Space.DescentSituation.exists_isAbsolutelySeparated_system_obj`.

The index set is asked to be small compared to the cofinality of the site's size cutoff. That is
the explicit form of the all-rings-in-the-site convention under which Stacks 07SF holds, and it
is used three times: to make the limit of the affine charts of the system an object of the site,
to make the ring of global functions of the limit the filtered colimit of those of the stages
(Stacks 07SI for the structure sheaf), and in the morphism descent system of Stacks 084W that
Stacks 084S is applied to. It is the same hypothesis the library's Stacks 084T and Stacks 086X
carry.

This is the case of an index set in the universe of the site; the registered statement,
`AlgebraicGeometry.Space.DescentSituation.exists_isAffineSpace_system_obj`, allows an index set
in an arbitrary universe. -/
theorem exists_isAffineSpace_system_obj_of_mk_lt (hI : #I < B.cutoff.ord.cof)
    (hX : IsAffineSpace B S hS D.limitCone.pt) :
    ∃ i, D.base ≤ i ∧ IsAffineSpace B S hS (D.system.obj (op i)) := by
  obtain ⟨i, hi, hres⟩ :=
    exists_isAffineSpace_system_obj_of_isTerminal (D := D.viewOverIntegers B S hS hZ)
      terminalIsTerminal hI
      ((isAffineSpace_viewOverIntegers_iff B S hS hZ (F := D.limitCone.pt)).2 hX)
  exact ⟨i, hi,
    (isAffineSpace_viewOverIntegers_iff B S hS hZ (F := D.system.obj (op i))).1 hres⟩

end ChartModels

end DescentSituation

end AlgebraicGeometry.Space

end
