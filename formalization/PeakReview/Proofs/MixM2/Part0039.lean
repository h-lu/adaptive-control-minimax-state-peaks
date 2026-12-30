module

public import PeakReview.Proofs.MixM2.Part0038

/-! Mixed root 2, leaves 686815 through 704572 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrlrrlrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x778f60f1e0373cce0f8ed83e079ad1a9d3403e87b99c03d1e67231e2ed34e60ecd8d8e6c6c1878f23ccd86707cc8eb1e590ed4d7203e63b360f607a6d1ad1d3681e666cc6ad1b33998d5a861dd9b0c6d8ecb6461b98d8d9b8686e99d9a30ec6e63603b4d8d6369b46b40ead9533666aa6a21e9cd1ad1d68da199acada534d9a6b29ac28773383e3998d6a3c6d4356c83e98db360f1d8366c6b46d8da07999b31ab51ccce66356a183d338d5a35a4e9acd1ad1b5a3686681cb4cead460
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrlrrrrll part_llrlrlrlrlrrlrrrrlr

theorem part_llrlrlrlrlrrlrrrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x73398d9399cc6c8d95ac4d69b51399cc6cd89cce6366c46d526aae948da746cb91a6a6b34d5ab0d6a2c399cc66ce631a9ab1cce6366c4e6731b235a5ad139d147364d35a9ad466b26a0
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x78bb1cd8738371bb21db39c3673826ae71ce1b8e7041e370edce1e136ce70d9ce081b363366c60e78f073c1b370e6730e6e1cce6073ce23667b1e10d9ccb99ce1ce39c139c5b36367308376473ce21ad5ce39c371ce09ccb99ce1ce39c10366c6ce31b363503d1eb61ba71b01e3d7301d9b1ce1ce39c076c6e1b1d96c8c6cdc3635d461ce398e71cc36365399cc6c6cb92872bb2d9a18dc6e1b1d5b230e73873869aa74e3b1d0d8d6503ad2d9a681bb2376683b71b0db3603d1bb21dce3706d9b00e5b64db30d9b4366d473603b1d1b36366c36639c58d9b1b1ce2c3669b34747529ad28d9b1b361b1cccc6cd8d8e7161b36366c36365b2535b19d4a06b64e8d696b480
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrllrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ec637630ee6c6c36cd80f1bb21dd38e61b71b00dce1b9c1e70f380ec746cd8d9b0d8e716366c6c738b0d9a6cd871d4a6b4a366c6cd86c6b31b363639c586cd8e66c36365c94d9b19d4a074e8d696b48376387873b360dd9b01bb1d0dd8e0ed9b0db3601b39c399cc367386cd9c07366c35b360da6d86c6e29ce38d946d2b46b6366c3639c5366c6c6ca356c95ca0d69a6cb587540
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrllrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x739ec0e7839b1cce61ce3673039e711acf63c21b399738e70e71ce09ce2e66c7339841bb239e710eae71ce1b8e704e65ce39c39c738206cd8d99366c6a0e71ec38738f1f01e3c39b1b60dc787339c06ccdb63b08d9b1b9b1b610d9b1b2d9b1b361365b2d9a20d99ec7846ccdb636c21b3639c5b36399cc26cb66c6cd840d9b1b3631b3635b180
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrlrlrlrrlrrrrrllrrl part_llrlrlrlrlrrlrrrrrllrrr

theorem part_llrlrlrlrlrrlrrrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrlrrrrrllrl part_llrlrlrlrlrrlrrrrrllrr

theorem part_llrlrlrlrlrrlrrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrlrrrrrlll part_llrlrlrlrlrrlrrrrrllr

theorem part_llrlrlrlrlrrlrrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7c71ce0ebd1e3c1cf01ce71ccf1c39c78f003cc7973c3e0f1e1cf003d8f61ec0e7b601ce371b60e78dac0ee1b1d8d1b34d9a1cd8e6c3666cd01b67b0e1ccf61ec0399e3c1ce371e07634da359a3b1a76346cd35806e339b1d8d873398739b0e730399cc761cce63b06ad5a0d9cc6e878d363668ec6c731ccd81ccd8db0e6731b60d59ac7407784e787c1cd8e6c399b30e731b3603d8f1ec0e7b01ce36b1b83b1e36b039b1cd1b34d9a1cd8e6c3666cd00f8d8f1c1cd8ec39c3b2d06e38e9b1d8d87339878e9b0d9cc0e6731e61cce63ce06ccd5b200
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrlrrrrrll part_llrlrlrlrlrrlrrrrrlr

theorem part_llrlrlrlrlrrlrrrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1f13c772b7871078f941b3633660f1739b0e706e3750ed9ce1ce704d5ce39c371ce083c6e1db70f09b67386ce7040d9b19b363035e761ce077670c72bb2d9a186b639d87385a1bc99d9c30f31e2b603cd8d8e71c078ee5a738d80f1eb603ce1e70770f380ee6370d3b2d918dc6e1b1aea30e71cc738e706c6ca733a636365a50e5765b3431b8dc34ead918739c39c2d3b1c763a1a6ca075a5b34d00f89e3e536e70f083c7ca0e671b336607a3f263733983e607c71a0f85e761ce0776c70c72bb2d9a1878ad8e761ce1a686f267670c3731e2b603b363639b1c00d99cc66cd8c6ce63367318d4d9b1876334eb19a1cb3636c67319b0e71d4c0
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7f842fd09f1cc78e0e787c1d8d9b0e6c639cd87301e5d0f8e3707338e70eb01f8d8e60dcba7600
  decide +kernel

theorem part_llrlrlrlrlrrlrrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrlrrrrrrl part_llrlrlrlrlrrlrrrrrrr

theorem part_llrlrlrlrlrrlrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrlrrrrrl part_llrlrlrlrlrrlrrrrrr

theorem part_llrlrlrlrlrrlrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrlrrrrl part_llrlrlrlrlrrlrrrrr

theorem part_llrlrlrlrlrrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrlrrrl part_llrlrlrlrlrrlrrrr

theorem part_llrlrlrlrlrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrlrrl part_llrlrlrlrlrrlrrr

theorem part_llrlrlrlrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrlrl part_llrlrlrlrlrrlrr

theorem part_llrlrlrlrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrll part_llrlrlrlrlrrlr

theorem part_llrlrlrlrlrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x72b4b7515ca6a8
  decide +kernel

theorem part_llrlrlrlrlrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6c6c5b4da36c6d0da6c6d36839c731ce39c0732d9a6d346ce36687507339c36730b6c6d1ba637486d8da36c6d06ccda4e66cc0d69b45b4b53699b4886ccb69b1b4d8738da6c1ce39c39c7380d5ce3670e71ce0d69ad036c6c5b4da36c6d0da6c6d36839c6cc738e701b4e2d9a6d31b38d9a1d406d6b13364dad35a269b5ac4c0db4b536ae899b488dce398e71ce0b7631b46e63686e98dd237631b41ab4d96a0ea5ab5688d9a733616d34e63731b46cd0ea1b0e67386ce616d8da374c6e90db1b46d8db03666c9b336606b4d68b696a6d336911ce398e71ce0b7631b46d8d86e98dd237631b41ab4d96a0ea5ab56883569b2d41b56ad10
  decide +kernel

theorem part_llrlrlrlrlrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9c731ce39c16e718db88dce31b90dd31b46ec637883569b2d41d4b566ad447334e6730b6c9a6cd1bc6368da686b50da1b39c366c2db1b46e98da1b6368db1b41ccd9399b3035a6d16d2d4da69b488e71cc738e705bb18dc8de31b4374c6d1bb18dc83569b4b50752d56ad106ad365a836ad5a236b35a2e5a6cd39134e96b35a263669ccd85b4d366378c6d1b4d0ea1b46cd62e5a6cce44d0ea1b0
  decide +kernel

theorem part_llrlrlrlrlrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrrllrl part_llrlrlrlrlrrrllrr

theorem part_llrlrlrlrlrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrrlll part_llrlrlrlrlrrrllr

theorem part_llrlrlrlrlrrrlrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x79c3b3e03669b4ad1b36356cd459b4a0ecd8766c1c3f0e1f707c06b4d35a6b075a3b3423b3668e71b36079c3ce0daa1d6c6cd60f31e7061ce3c71b0e71d8e3c7035a66b4d43669ab51ccd8d66a1366ce1ccd9b06d51ad34d9a6ac21e71b361ce3c66c0f3879c1ad335a6a83ccd9a39c6cd81e70f3836a839c74e3b1c1ce9ce072cd35a3659b2c6a1cce68d9ac399cd1b2391ce3c71b0e71d8d8f1c0d69a6b4d58369b1ab51cd368d729106ab95a6a1d3ac2cd94e568eb476685c9d4eb42c6ab54ae509dd0ec7613c6e88d6c6ce61c6ad649d3a2e43ad8d9ac1e63ce0c7743b1d846cd9c399b360d6a8d69a6cd356135b1b39871ab5988368e565b2b53510
  decide +kernel

theorem part_llrlrlrlrlrrrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e70f3835a66b4d60eb476684f3879c1b54753ad08ee8763b09e37446d8d730e356b24e9d85c876c6d60f31e7063ba1d8ec2366ce1ccd9b06d51ad3535a6ac26b636730e356b241b1cacb65729a89b4d8e59a3c6e89b1d3b0b93960cda90
  decide +kernel

theorem part_llrlrlrlrlrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlrlrrrlrll part_llrlrlrlrlrrrlrlr

theorem part_llrlrlrlrlrrrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6eddc71b8dc036f339c036db8dc39b1b806dd9c6e3600738e70bce39c1cdb30e7839b661cdb3039b4736873639b00d9cc5d730e71b8738e706d8d8e6c6d8039c785ce71ce0e6d98736cc1cdb30e6d981cd8e6c39b1cd80738e70bce39c1cdcc39c39b661cdcc0e6c7361cd8e6c00f38e7066e370dc6e0d5b23566b4d4476730cd9c6e361c7487c71e3c0dad0e786e1cdc39e0732e9c46cd88f38e7069b8dc371b8356c8d69ad100
  decide +kernel

theorem part_llrlrlrlrlrrrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f379e1bc1cf0e78036ee370de1b8039bcf0e6e0f8737007379b86f07370e6e000e7e38365cd8e6d9839b1cd839c7368738e6c03b9c7381ce3c2e6d98736cc1cdb30e6d981cdb0e6d839b1cd803e46db1cd86db0738e70e71ce01f38e70365cd8e6d9839b1cd839b1cd8738e6c00f38e70738e7839c738399cc5cb9887a6366c6cd1b36366c1d07c71e3c0db86e1cdc36e07334b99cc43ab5a1b34d93669b3421dc6e0e71ce1b8e70738b943b1b36366c3560f8f0f1e073c39b839e1cdc0e6731738e621d69ae4366c6cd87400
  decide +kernel

theorem part_llrlrlrlrlrrrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrrlrrll part_llrlrlrlrlrrrlrrlr

theorem part_llrlrlrlrlrrrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1bb7c71b8dc036f38e700dbb8dc371b806ddc71b8dc00738e70bce39c1cdb30e6e60e6d98736cc0e6d1cda1cdb0e6d00e67385f239c6e1cdcc39c1cd8d8e6d1cd803c785b39c73839b661cdb30736a39b6607368e6d836c736c01ce39c2f38e70736cc39b9839b661cdb3039b47368736c39b400f38e7066e370dc6e0d69ad0d5a9ad3511d9cc3371c6e370746b521e71ce0ec3786e1b63781cb4e9c46b4d68d9a6b423ce39c19b8dc371b8359b23569ad35100ddbad81f06de66ce036eb600d696d9c6e361b38d9b01b73398d9cc07339c2f2e70738dc39b873836c6c7368db00e973671b8d86ccd9b007a3399b3858d9ad8a3ad866cd8dc6c33a473399b38500
  decide +kernel

theorem part_llrlrlrlrlrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrrlrrl part_llrlrlrlrlrrrlrrr

theorem part_llrlrlrlrlrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrrlrl part_llrlrlrlrlrrrlrr

theorem part_llrlrlrlrlrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrll part_llrlrlrlrlrrrlr

theorem part_llrlrlrlrlrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce2cdc53a568e99675a3ad0b46cad4adaa50
  decide +kernel

theorem part_llrlrlrlrlrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b5738bc668d9b51b361b361d8f0ec701b995cd8db0e70d681b9c5ce343732c1b5a73134dad39689a36c6c6e5c9cc4d036dad234d9a3a836d362db26d46d936c86d36369b41ce398e71ce03996ccd9a3671b30ea0d9ce1ad85b6636c8db31b64369b46d8da0e672733981ad368b725a9b34da44356cd8da6c36c6d839c7387339c06e71b38763c1d3a06d8d8b69b46d3686d36369b41ce398e71ce03996ccd9a3671b343a80db5266c9b5a72d134db52606d96a6d5a4cda4436e717638e60dccb50d96d36369b0e6d1cd839c738738e701b9c6ce1ce3706b4e80dce39c399ce1cc1b9c69d20dcce4d1b46e361b9731ae44d36cd366c346d406d9a6d5c931b346b4e80
  decide +kernel

theorem part_llrlrlrlrlrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrrll part_llrlrlrlrlrrrrlr

theorem part_llrlrlrlrlrrrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1f18f363706db1b31d8d80f3639c1cf1c7860f9b1cc1e0d66c5c9acb5a62c6ad46ad936673172359a83b1d38da86d1b3333536699b1721ad58cd999b21c3b399cc39cd81e38d9a6b46cd8d681d9b361ce399b03b87706b4b5a6a06f0cd9ad1ad4736366c0d9cc733586d8d9b068e71b8ec70739d81cb34d5a35672c6b41ccd8d66b0e6731b3358341dc78366cd8d9a39b183ce3b19cc3b1cec60770f83669ad1b363503b3398736398c73c3366cb1b346cd8c399cc6cd87398c681b54ae53535a66b4c59b54a6ad075a3ad838d93ad1d9a17235a66c59ab54a3b61d86b591cc9d9b0ecd838d91b362e4d9b1608
  decide +kernel

theorem part_llrlrlrlrlrrrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x78f0ec678c78f0b713b34766c16c879c38eb46371ca763c339d103b1d86b4d4d9b1ab40f3879b06cd8dac6d685a6b668b0f19b1b668e6cd82d69366b46e35a1720766c3b360d56b4c0
  decide +kernel

theorem part_llrlrlrlrlrrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrrrrlll part_llrlrlrlrlrrrrrllr

theorem part_llrlrlrlrlrrrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7b361d83735366b40f66c3b3606cd96cd03e85b3635a36d1cd06cd8d9b0dc6d836873d86f036ecd80d69ac6cd3568366c6b37146cd8d9ac183e31d9ad1cdb01db361b9b0399ccd639c6b4079c7839c786b60f85b4da35a8db46cd06cd8e66b0dcc73983680da56a6a6ab5a62cda94d5a0d999e3c2d1ad2d698ad6a946b633c78668d9a66cc5c9ad335a6284f5a3b341cf0da87b1d60ec76186d9b0d9bc360d65ad343669b2b51b363715b284db386cd9b06d51ad34d69ab421db361b66c0f1e1acb5a6a0ed68db360763b836a0d9b8e781cdd81ad3568da6b1ab506cd8d66a36731acd60c6ce66c39c7638f1835a5ad350d9a6cad46cd8d5a841aad5a61cea2b65395a3ad1d685c9d3ac2c6ad64ae508
  decide +kernel

theorem part_llrlrlrlrlrrrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x79c3ce0d9b1d4eb42cd9473363ad1e685b2753ad0b40eb61d6c1ab5a43ce1e706cd395a366c6e2ce50766c3b360e0
  decide +kernel

theorem part_llrlrlrlrlrrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrrrrlrl part_llrlrlrlrlrrrrrlrr

theorem part_llrlrlrlrlrrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrrrll part_llrlrlrlrlrrrrrlr

theorem part_llrlrlrlrlrrrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7b7787873e0dbc00efc3803778b9d86e03c6ec7361db0738e70e71ce00ef16e39c3700e78b66c1b9c7386cd81ba3760767383c78738e706ce560e6ce3670d9b1b360d9b03ad878f0d9b07366c6cd86cd800
  decide +kernel

theorem part_llrlrlrlrlrrrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7b7c7878f00ef880dcde2dd87839b361d8763b0e7600ef1738f00de339b1cd86ce606e71ce1ce1ad36681cf1e1e3c1e36366c3c66e303738e70e71ce0d66b406ece0dce2d8378e399e31cce606e71ce1ce1b003e6f8dc371b806df1e1e3c01b7c6e1bc039bcf0de0e7873c001bd86cb9b1cda873639b0738e70e71ce01de383c65cdb30e6d9839b51cdb3039c736c1ce39b401cdd8e6c3b0e71ce1ce39c03d86cb9b1cdb21cd8e6c1ce39c39c73801d8dc6e1b8dc1b34d9a3666cc0dce36639c6ce0ea0ecd86e370e71b83666a6ccd9a0763669b26ccd9a10ec78dc3c6e0dc66cc6ccd981b9c6ce1ce39c1b0766c39c738738e706ccd98d99b303b1b38d9a3671b383800
  decide +kernel

theorem part_llrlrlrlrlrrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrrrrrl part_llrlrlrlrlrrrrrrr

theorem part_llrlrlrlrlrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrrrrl part_llrlrlrlrlrrrrrr

theorem part_llrlrlrlrlrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrrrl part_llrlrlrlrlrrrrr

theorem part_llrlrlrlrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrrl part_llrlrlrlrlrrrr

theorem part_llrlrlrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrl part_llrlrlrlrlrrr

theorem part_llrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrl part_llrlrlrlrlrr

theorem part_llrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrll part_llrlrlrlrlr

theorem part_llrlrlrlrrlll : start.l.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1da367193b1c731e386d1b356366c36c6c236ca6ce32d9b10db1ce38cc7390b66c5a6cd8b1ab51cb64d44ed1ac6b5b0d9b11cd366cd887638ecd86b0e71cd41c6cd8b4d9b1b3616a366ad0d59b362d46cd826cda366c6cd84e71b5a236666ad9a27368b6435b361b3631b36c366c6cd846cd9b136669ab668838d5b345a6cb1b4b3586cd8d98b5359b345a8d5a6cad0473366366c39cc730b566c4d96c9b4b1ccb39c5a86ccd99a366c16acb5355a8873b0e70f1e0d399ab1d1ce63a139ac6b66c366c61cd6359b3630738e6b0e71ce06c9b362d4d99b316ca366ab4399b351b308e71c7899c9ce3663b0e71ce1d0cd6416ad58ad6a5356a3569aad4ac6ad508
  decide +kernel

theorem part_llrlrlrlrrllrll : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74d6c2da4dc5c8d5b3169b4b0d9b1ccd9c16b359a26d8d6c2da91acd8d69b0b64d99b345c82d6672b4d684e59b1cb346e8b939635ac59cb05b548d969ca6ad46b58b4da5a359aa1726b4d63966a6ad42d0e71b361cd85ad358d9b1ad09b398e66ce0b599ad3611b34d3662d6cc4d66c6b4d85b48738cb66c6d1b361399ce1ce16cd358d9b1ad08e656d1b36368e70b5816d4b3963568d666c5a6b62d1acd609ad8d6c2d6b13745c8d9a6b361726b662d0d731b3616cd366c27636c2d6b446cd8d9b0b65366c6cd85ca0b5a6a6cb35356a11b34b4d66cc5a366b0e66cd1c2d56b4c4d6c5a6d2d1ab3546acd4d95a8d726c45b5482
  decide +kernel

theorem part_llrlrlrlrrllrlrl : start.l.l.r.l.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel
