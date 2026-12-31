/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SiteGluingBySize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite

/-!
# Representability of a sheaf from an open covering of bounded size

Let `c i : C i ⟶ K` be representable open immersions of presheaves on the big fppf site of
`S` that cover `K`, and `h : H ⟶ K` a morphism from a sheaf whose base changes along the `c i` are
representable.  Then `H` is representable if there are at most `|T| ^ ℵ₀` of them, each of size at
most `|T| ^ ℵ₀`, for some scheme `T` of the site.

## Main results

* `AlgebraicGeometry.Space.isRepresentable_of_locally_covering_of_le_power`

## References

* [Stacks Project, Tag 02WR](https://stacks.math.columbia.edu/tag/02WR)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Representable open immersions of presheaves are stable under base change. -/
theorem presheaf_openImmersions_of_isPullback
    {K : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u}
    {Ci : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {c : ∀ i, Ci i ⟶ K}
    (hopen : ∀ i, (openImmersionOver B S hS).presheaf (c i))
    {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {h : H ⟶ K} {X : I → BigFppfOver B S hS}
    {p : ∀ i, yoneda.obj (X i) ⟶ H} {q : ∀ i, yoneda.obj (X i) ⟶ Ci i}
    (hp : ∀ i, IsPullback (p i) (q i) h (c i)) (i : I) :
    (openImmersionOver B S hS).presheaf (p i) :=
  (MorphismProperty.relative_isStableUnderBaseChange (openImmersionOver B S hS)).of_isPullback
    (hp i).flip (hopen i)

/-- If the `c i` cover `K` and `h_{X i}` is the fibre product of `H` and `C i` over `K`, then
`∐ h_{X i} ⟶ H` is locally surjective. -/
theorem isLocallySurjective_sigmaDesc_of_locally_covering
    {K : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u}
    {Ci : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (c : ∀ i, Ci i ⟶ K)
    (hcov : (⨆ i, Subfunctor.range (c i)).sheafify (BigFppfOver.topology B S hS) = ⊤)
    (H : Sheaf (BigFppfOver.topology B S hS) (Type u)) (h : H.obj ⟶ K)
    {X : I → BigFppfOver B S hS}
    (p : ∀ i, yoneda.obj (X i) ⟶ H.obj) (q : ∀ i, yoneda.obj (X i) ⟶ Ci i)
    (hp : ∀ i, IsPullback (p i) (q i) h (c i)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc p) := by
  constructor
  intro U s
  have hs : h.app (op U) s ∈ ((⨆ i, Subfunctor.range (c i)).sheafify
      (BigFppfOver.topology B S hS)).obj (op U) := hcov ▸ trivial
  refine (BigFppfOver.topology B S hS).superset_covering (fun W a ha ↦ ?_) hs
  obtain ⟨i, y, hy⟩ : ∃ i, ∃ y, (c i).app (op W) y = K.map a.op (h.app (op U) s) := by
    simpa [Subfunctor.sieveOfSection, Subfunctor.iSup_obj] using ha
  obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback ((hp i).map ((evaluation _ _).obj (op W)))
    (H.obj.map a.op s) y ((NatTrans.naturality_apply h a.op s).trans hy.symm)
  refine ⟨(Sigma.ι (fun k ↦ yoneda.obj (X k)) i).app (op W) x, ?_⟩
  rw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
  exact hx

/-- Let the representable open immersions `c i : C i ⟶ K` cover `K`, and let `h_{X i}` be the fibre
product of a sheaf `H` and `C i` over `K`.  If there are at most `|T| ^ ℵ₀` indices and each `X i`
has size at most `|T| ^ ℵ₀`, where `T` is a scheme of the site, then `H` is representable. -/
theorem isRepresentable_of_locally_covering_of_le_power
    {K : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u}
    {Ci : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (c : ∀ i, Ci i ⟶ K)
    (hcov : (⨆ i, Subfunctor.range (c i)).sheafify (BigFppfOver.topology B S hS) = ⊤)
    (hopen : ∀ i, (openImmersionOver B S hS).presheaf (c i))
    (H : Sheaf (BigFppfOver.topology B S hS) (Type u)) (h : H.obj ⟶ K)
    {X : I → BigFppfOver B S hS}
    (p : ∀ i, yoneda.obj (X i) ⟶ H.obj) (q : ∀ i, yoneda.obj (X i) ⟶ Ci i)
    (hp : ∀ i, IsPullback (p i) (q i) h (c i))
    {T : Scheme.{u}} (hT : B.Contains T) (hIT : #I ≤ T.size ^ ℵ₀)
    (hX : ∀ i, ((BigFppfOver.toScheme B S hS).obj (X i)).size ≤ T.size ^ ℵ₀) :
    H.obj.IsRepresentable :=
  have hκ := Cardinal.power_aleph0_lt_of_isStrongPrelimit B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit hT
  isRepresentable_of_openCharts H X p
    (presheaf_openImmersions_of_isPullback B S hS hopen hp) (hIT.trans_lt hκ) hκ hX
    (isLocallySurjective_sigmaDesc_of_locally_covering B S hS c hcov H h p q hp)

end AlgebraicGeometry.Space
