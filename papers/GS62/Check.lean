import GS62

-- Paper statements
#print axioms GS62.MarriageProblem.theorem1
#print axioms GS62.MarriageProblem.exists_isManOptimal
#print axioms GS62.MarriageProblem.exists_proposal
#print axioms GS62.MarriageProblem.exists_husband
#print axioms GS62.MarriageProblem.exists_wife
#print axioms GS62.MarriageProblem.procedures_agree_iff
#print axioms GS62.AdmissionsProblem.isStable_deferredAcceptance
#print axioms GS62.AdmissionsProblem.theorem2
#print axioms GS62.AdmissionsProblem.IsOptimal.unique
#print axioms GS62.AdmissionsProblem.IsStable.card_eq_quota

-- The printed definition of instability
#print axioms GS62.theorem2_as_printed_false
#print axioms GS62.AdmissionsProblem.theorem2_as_printed
#print axioms GS62.AdmissionsProblem.not_isUnstableAsPrinted_none
#print axioms GS62.AdmissionsProblem.isStable_iff_not_isUnstableAsPrinted

-- Beyond the paper
#print axioms GS62.AdmissionsProblem.deferredAcceptance_le_of_isFair
#print axioms GS62.AdmissionsProblem.rejections_stop
#print axioms GS62.AdmissionsProblem.isStable_iff_exists_isNashEquilibrium

-- Examples
#print axioms GS62.example1_isStable_iff
#print axioms GS62.example2_isStable_iff
#print axioms GS62.example2_no_first_choice
#print axioms GS62.example3_no_stable_pairing
#print axioms GS62.exampleTen_stages
#print axioms GS62.theorem1_example1
#print axioms GS62.theorem2_sample
