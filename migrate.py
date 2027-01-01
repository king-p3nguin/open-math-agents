"""Apply just the version adaptations to the pinned edition of the proof."""
import re

sub={'ite_eq_left':'if_pos','ite_eq_right':'if_neg','dite_eq_left':'dif_pos','dite_eq_right':'dif_neg'}
# Leave files outside the seven-color import closure in their original form.
unchanged={
 'OAI/Analysis/PlaneSpectrum/Fourier.lean',
 'OAI/Geometry/PlaneColoring/Accumulation.lean',
 'OAI/Geometry/PlaneColoring/BinaryPalettes.lean',
 'OAI/Geometry/PlaneColoring/BoundaryTrace.lean',
 'OAI/Geometry/PlaneColoring/DiskAverages.lean',
 'OAI/Geometry/PlaneColoring/Expansion.lean',
 'OAI/Geometry/PlaneColoring/GraphCuts.lean',
 'OAI/Geometry/PlaneColoring/Interfaces.lean',
 'OAI/Geometry/PlaneColoring/PaletteDensity.lean',
 'OAI/Geometry/PlaneColoring/PlanarCovers.lean',
 'OAI/Geometry/PlaneColoring/Transitions.lean',
}
def transform(name,s):
 if name in unchanged:return s
 s=re.sub(r'\b(?:d?ite_eq_left|d?ite_eq_right)\b',lambda m:sub[m[0]],s)
 # Move named APIs back to the versions in the 4.33.1 mathlib dependency.
 for a,b in [
 ('Mathlib.Basic.Real.Basic','Mathlib.Data.Real.Basic'),
 ('import Mathlib.Topology.Algebra.Group.Order\n','import Mathlib.Topology.Algebra.Order.Group\n'),
 ('@Measurable.of_eval','@measurable_pi_lambda'),
 ('Measurable.of_eval','measurable_pi_iff.mpr'),
 ('EventuallyEqSet.mem_interior_iff','EventuallyEq.mem_interior_iff'),
 ('eventuallyEmptyOrUniv_iff','eventuallyConst_set'),
 ('compProd_map_condDistrib hp.aemeasurable ','compProd_map_condDistrib '),
 ('Finset.prod_le_prod₀','Finset.prod_le_prod'),
 ('.antilipschitzWith','.antilipschitz')]:
  s=s.replace(a,b)
 if name.endswith('/HarpGap.lean'):
  s=s.replace('; norm_num',' <;> norm_num')
 if name.endswith('/Tiles/Snapshot/Junction.lean'):
  s=s.replace('rw [(S.wit_inj j).encard_range]','refine le_trans ?_ (S.wit_inj j).encard_range')
 if name.endswith('/MeasurableProper.lean'):
  s=s.replace('inferInstanceAs (IsProbabilityMeasure (Measure.map circleDir normalizedAngleMeasure))','Measure.isProbabilityMeasure_map measurable_circleDir.aemeasurable')
  s=s.replace('unfold circleArcMeasure\n  infer_instance','unfold circleArcMeasure\n  exact Measure.isProbabilityMeasure_map measurable_circleDir.subtype_mk.aemeasurable')
 if name.endswith('/ProbabilityMeasureEmbedding.lean'):
  pre,post=s.split('lemma range_probability_map')
  pre=pre.replace('μ.map f)', 'μ.map hf.aemeasurable)').replace('ν.map g)', 'ν.map hg.aemeasurable)')
  post=post.replace('μ.map f)', 'μ.map hf.measurable.aemeasurable)').replace('ν.map hf.invFun,', 'ν.map hf.measurable_invFun.aemeasurable,')
  s=pre+'lemma range_probability_map'+post
 if name.endswith('/CompactFactors/Centers.lean'):
  s=s.replace('μ.map (fun point => point + v)', 'μ.map (continuous_id.add_const v).aemeasurable')
  s=s.replace('.map (fun point => point + -v)', '.map (continuous_id.add_const (-v)).aemeasurable')
  s=s.replace('μ.map O)', 'μ.map O.continuous.aemeasurable)')
  s=s.replace('e.coordinate (d / z)),\n      inferInstance⟩','e.coordinate (d / z)),\n      Measure.isProbabilityMeasure_map (e.measurable_coordinate.comp (measurable_id.div_const z)).aemeasurable⟩')
  pre,post=s.split('theorem frequencyLaw_equiv')
  s=pre+'theorem frequencyLaw_equiv'+post.replace('μ.map T)', 'μ.map hT.aemeasurable)').replace('μ z).map O :=','μ z).map O.continuous.aemeasurable :=')
 if name.endswith('/RegularCoverOfField.lean'):
  s=s.replace('μ.map F, inferInstance','μ.map F, Measure.isProbabilityMeasure_map hF.aemeasurable')
 if name.endswith('/PlaneSpectrum/Basic.lean'):
  s=s.replace('convert h using 1\n      first | rfl | (apply Complex.ext <;> simp; ring)','convert h using 1 <;> first | rfl | (apply Complex.ext <;> simp <;> ring)')
 if name.endswith('/CompactFactors/Centers.lean'):
  s=s.replace('    exact Measure.map_smul ((μ : Measure G) (e.coset z))⁻¹\n      (e.measurable_coordinate.comp (measurable_id.div_const z)).aemeasurable\n','')
  s=s.replace('    (f := fun point : ℂ => point + -v) (continuous_id.add_const (-v)).aemeasurable,','    _ (fun point : ℂ => point + -v),')
  s=s.replace('Measure.map_smul _ O.continuous.aemeasurable,','Measure.map_smul _ _ O,')
  for thm in ['center_mem_coset','quotient_center','center_mem_ordinary_iff']:
   s=s.replace('omit [MeasurableMul₂ G] [MeasurableInv G] in\ntheorem '+thm,'theorem '+thm)
 if name.endswith('/ProbabilityTopologicalEmbedding.lean'):
  s=s.replace('μ.map f','μ.map hf.continuous.aemeasurable')
 if name.endswith('/CompactFactors/ConditionalSelection.lean'):
  s=s.replace('[condDistrib_comp hp\n','[condDistrib_comp p\n').replace('condDistrib_self hp.aemeasurable]', 'condDistrib_self p]')
  s=s.replace('  obtain ⟨w, ⟨hwenc, hwmem, hwIp, hwIm, hwbin, hwup⟩, hwf, hmany⟩ :=','  letI : IsProbabilityMeasure (μ.map p) := Measure.isProbabilityMeasure_map hp.aemeasurable\n  obtain ⟨w, ⟨hwenc, hwmem, hwIp, hwIm, hwbin, hwup⟩, hwf, hmany⟩ :=')
 if name.endswith('/PolishProbabilityProof.lean'):
  s=s.replace('μ.map f','μ.map hf.continuous.aemeasurable')
 if name.endswith('/CompactFactors/RelativeCenters.lean'):
  s=s.replace('μ.map (e.center μ)','μ.map (e.measurable_center_fixed μ).aemeasurable')
  s=s.replace('condDistrib_comp (μ := μ) hp.aemeasurable','condDistrib_comp (μ := μ) p')
  s=s.replace('omit [MeasurableMul₂ G] [MeasurableInv G] in\nlemma centerMap_mem_ordinary_iff','lemma centerMap_mem_ordinary_iff')
  s=s.replace('        (fun point : G => k • point) := by','        (measurable_const_smul k).aemeasurable := by')
 if name.endswith('/PlaneSpectrum/Multipliers.lean'):
  s=s.replace('eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (mul h hm hn v))\n    (Lp.aestronglyMeasurable v)','eLpNorm_congr_norm_ae')
 if name.endswith('/CompactFactors/RelativeCenters.lean'):
  s=s.replace('condDistrib_comp (μ := μ) p hf','condDistrib_comp (μ := μ) (mβ := ‹MeasurableSpace Y›) p hf')
 if name.endswith('/Cover/GenericStationaryLaw.lean'):
  s=s.replace('μ.map (fun H => H.shift (Site.vec z))','μ.map (continuous_shift (Site.vec z)).aemeasurable')
 if name.endswith('/PlaneSpectrum/FourierTests.lean'):
  s=s.replace('  unfold differenceLaw\n  infer_instance','  unfold differenceLaw\n  exact Measure.isProbabilityMeasure_map (measurable_fst.div measurable_snd).aemeasurable')
 if name.endswith('/Cover/StationaryPersistence.lean'):
  s=s.replace('let ν (n) := m.map (f n)','let ν (n) := m.map (hf n).aemeasurable')
 if name.endswith('/PlaneSpectrum/ConditionalSpectrum.lean'):
  s=s.replace('isAlgebraic_iff_isIntegral.mpr (Complex.isIntegral_I ℚ)','show IsAlgebraic ℚ Complex.I from mem_algebraicClosure_iff.mp imagUnit.property')
 if name.endswith('/CompactFactors/Approximation.lean'):
  for line in ['  exact DifferenceInvariant.invariant (μ.map p)','  have hv := CompactApproximation.vector_of_scalar (μ.map p)','  obtain ⟨m, hm, g, hg⟩ := UniformEnumeration.constant_uniform_lists (μ.map p)']:
   s=s.replace(line,'  let : IsProbabilityMeasure (μ.map p) := Measure.isProbabilityMeasure_map hp.aemeasurable\n'+line)
 if name.endswith('/CompactFactors/ConditionalLimits.lean'):
  for x in ['p','P','b','q']:
   s=s.replace(f'IsProbabilityMeasure (μ.map {x}) := inferInstance',f'IsProbabilityMeasure (μ.map {x}) := Measure.isProbabilityMeasure_map h{x}.aemeasurable')
  s=s.replace('IsProbabilityMeasure ((μ.map p).map (v n)) := inferInstance','IsProbabilityMeasure ((μ.map p).map (v n)) := Measure.isProbabilityMeasure_map (hv n).aemeasurable')
 s=s.replace('  change EventuallyEmptyOrUniv s (ae ν)\n','').replace('EventuallyEmptyOrUniv','EventuallyConst')
 if name.endswith(('/CompactFactors/Functions.lean','/PlaneSpectrum/Representations.lean')):
  s=re.sub(r'\.lipschitzWith\b','.lipschitz',s)
  s=s.replace('  let ν := μ.map π\n  let : IsProbabilityMeasure ν := inferInstance','  let ν := μ.map π\n  let : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hπ.aemeasurable')
 if name.endswith('/CompactFactors/Separability.lean'):
  s=s.replace('    Family.meanNorm (μ.map q) M (covariance μ q φ v w) = 0 := by','    let _ : IsProbabilityMeasure (μ.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable\n    Family.meanNorm (μ.map q) M (covariance μ q φ v w) = 0 := by\n  intro hprob')
 if name.endswith('/CompactFactors/Factors.lean'):
  s=s.replace("  have hJ := joint_measurable q hq\n  let E :", "  have hJ := joint_measurable q hq\n  let : IsProbabilityMeasure (μ.map J) := Measure.isProbabilityMeasure_map hJ.aemeasurable\n  let E :")
 if name.endswith('/CompactFactors/AlgebraModels.lean'):
  s=s.replace('Measure.fst_map_prodMk hq measurable_id','Measure.fst_map_prodMk measurable_id')
 if name.endswith('/PlaneSpectrum/SpectralMeasure.lean'):
  s=s.replace('((memLp μ f ∞).fun_mul (Lp.memLp g))',"((Lp.memLp g).mul' (memLp μ f ∞))")
  s=s.replace('  · rintro _ ⟨element,rfl⟩\n    infer_instance\n  · rintro _ ⟨left,rfl⟩ _ ⟨right,rfl⟩ _','  · rintro _ ⟨left,rfl⟩ _ ⟨right,rfl⟩')
  s=s.replace('  · rintro _ ⟨left,rfl⟩ _ ⟨right,rfl⟩ _','  · rintro _ ⟨left,rfl⟩ _ ⟨right,rfl⟩')
  s=s.replace('  let := adjoin_comm U\n  inferInstance','  let := adjoin_comm U\n  (StarAlgebra.adjoin ℂ (Set.range (fun g => (U g : H →L[ℂ] H)))).commRingTopologicalClosure mul_comm')
 if name.endswith('/PlaneSpectrum/RadialEnergy.lean'):
  for line in ['  let : ErgodicVAdd Rot Y (μ.map q)','  have he : radiusFamily μ q hq r = Family.energy','  let ν := DifferenceFourier.differenceLaw (μ.map q)']:
   s=s.replace(line,'  let : IsProbabilityMeasure (μ.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable\n'+line)
 if name.endswith('/PlaneColoring/BorelTransfer.lean'):
  s=s.replace('    simpa only [← Lp.enorm_def] using (tsum_enorm_ne_top_iff_summable_norm.mpr hs)','    · exact fun n => Lp.aestronglyMeasurable (g n)\n    · simpa only [← Lp.enorm_def] using (tsum_enorm_ne_top_iff_summable_norm.mpr hs)')
 return s
