module

public import PeakReview.Proofs.MixZ21.Part0039

/-! Mixed root zero, proposed leaf ranks 20131957 through 20154443. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrllrrllrlrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cae71a2b5c96cd3a566c26b65b311b1b4cdd9318b5a59a9b1ce2cd6361d0d6cd356a6c23ad49e906e71d26ce39c1c3ab948f524d96cd8dc70d69b8e0d5d33079c69b8e611e574e313c81ad48f6a4cd35b2d989e91b0b79290
  decide +kernel

theorem part_llrlrlrrllrrllrlrrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d38d35d35a8c74748f928cd9a6cd85bc89cb4d9b0e969b2d83666cce81ab662d359d1ad3a186b3738e4d9c730e1da906b336359b1b0d6a3cc791b50d749cb46d39721ccd3c8d6731b9c03669b3616e89ad366c3969ad83a6763035a9ad19ba46e52dc6c6ce1ccdc371c1ab9983ccd39c72206cb663ca0
  decide +kernel

theorem part_llrlrlrrllrrllrlrrrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3ccd39c689ea4367235a97499b52e59c731b3636c9c1d0eae66886ceb5260
  decide +kernel

theorem part_llrlrlrrllrrllrlrrrrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366e8dd0359ae1ace6c0d9a6cd8738e4dc71d4c0dd2e475d21acb666399cc3b85ac9b38e60366c6cd4d86b9c3b8e06ad98d7286b4e5c8e9cb90d966c7986cccd6399b00db2746c7364da361d1e4f30e1b2d6359b360e5b26cb38e59c0d99b34738d3671cc06ccd9a2d9366c6ce706b370d9b381ad4da80d5ac6b63706b535a6c1cacd8d966b1b0dd86c73a1b36371c07a38f385c9b339c1d8bce136666cc06b63635a6b0db8dc1e6c0d99b361ce34e71e4c0dd2e475c86b2d998e66c396cc9cf0e601ccda3c98e761cf06d93a0d5b30ee38767072b99839726ccd967072e4f166b306cd9b0d9ce0e5c71ce1b36700f266c6d93a361d1d3cc31ab58d9b360e5a9acd683666cc7334d9c7200
  decide +kernel

theorem part_llrlrlrrllrrllrlrrrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrrllrrllrlrrrrll part_llrlrlrrllrrllrlrrrrlr

theorem part_llrlrlrrllrrllrlrrrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73a2dcc746e70e86d0d7356a236b49d0da6b519b670f30d9b86e70356cc1b8b5a73339c686b41ae5d313c83e4f30e87647a926aec71ab99a0f4e383cae71a2790356cc4
  decide +kernel

theorem part_llrlrlrrllrrllrlrrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrllrrllrlrrrrl part_llrlrlrrllrrllrlrrrrr

theorem part_llrlrlrrllrrllrlrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrlrrllrrllrlrrrl part_llrlrlrrllrrllrlrrrr

theorem part_llrlrlrrllrrllrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlrrllrrllrlrrl part_llrlrlrrllrrllrlrrr

theorem part_llrlrlrrllrrllrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlrrllrrllrlrl part_llrlrlrrllrrllrlrr

theorem part_llrlrlrrllrrllrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llrlrlrrllrrllrll part_llrlrlrrllrrllrlr

theorem part_llrlrlrrllrrllrr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x795d4a52bd9c63a3a4d5b3631e51d4e0f28ea47ca512
  decide +kernel

theorem part_llrlrlrrllrrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlrrllrrllrl part_llrlrlrrllrrllrr

theorem part_llrlrlrrllrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrllrrlll part_llrlrlrrllrrllr

theorem part_llrlrlrrllrrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7d0b2de55e33935066f511a8d66d2b8c5d372274b46b62f136d2358d9b1d1b68c6b5b11aad3835a355ccccd46b4cda5a706b435cc5e8835a36ac5cb335b26b919ada46b08
  decide +kernel

theorem part_llrlrlrrllrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrlrrllrrll part_llrlrlrrllrrlr

theorem part_llrlrlrrllrrrllll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d2e933d49364d9b316b35989d2d6a47969d38e44e1ae93390
  decide +kernel

theorem part_llrlrlrrllrrrlllrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb5ac4d731b36373072e9836d359ccd0c375a89d0d6a5b4e8e86ccd9c36c783a71e63a072da4d6cc6cd37307a072e935a733399a1ad0dd6a303669e4cd83e1c7649cd9c3b0ee1c1e50e6b1b5a1e63723671b981e706b4da35a68d69ab5a0f81acd8d69b0d68dae50ed1e1acd635a6b03666cd16a6d8dac3666ce01da3c3671b6706b636ce03d8f0369a73586b98d9a6ce6079c0d9b1b4d8763b06ccd98e669ce3981cb5a6b46b4d681b36359b0e8d6d43ad1da1b3a359ac01ad3974ec3874359da930d99b345b626d8dac356b06b4b369b6186b36b4d9a27900f1c726da5ab588e398751c9ad8b4d971b0d6c5a6e9d1d438366c6cd87476a1e706cd98b3e06cd8b4dc5b63ac359b307c40d99b31ab9680
  decide +kernel

theorem part_llrlrlrrllrrrlllrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b3633669cd1b4d6b035acd98c35acd98b1e943a78738758ec35b1ad3681ae2db1d874e81ad2cd9a6cd86d1da836b58b0399a7c4cd1e50f4e873711b636c36d0cdb1661e9c35ce23c9d1b38d9d09b36374306cd8b363730dc6e86672cc6d2d35c700
  decide +kernel

theorem part_llrlrlrrllrrrlllrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7364e8d5b31b34db0396b4db835a6d80d9a6d1d368733b435b1b3637300d99ccd1d1b5ac1ad8e9c8d66cc73398d9cc06b58b366c6cd8746d5ad00f1c6ccd9b0dcc760769ad8735a07638d6b1b3a0f1c78dce0d69b601b8d8d9cc35ac3ad366839c9d1b3366c367386d9c0359b3471e86cd8e9b0d6c3ccd399cc00f16cd989b5c91cc75ac2d9a6cd84d733a708d6b49e906b5a6b470f23b5263716b98d9cc35ac1b711b59ccd13c80e761e6c73618e9c6ce8d9cc21e70ed93c86b66e1b36181b636c3666ce0cdb1b6198d9d1acec19e706b4b9383b1d86ce6366c19b636c399b3831ad3b0d69ccd839b50f38369ad35a19dc00
  decide +kernel

theorem part_llrlrlrrllrrrlllrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlrrllrrrlllrlrl part_llrlrlrrllrrrlllrlrr

theorem part_llrlrlrrllrrrlllrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrllrrrlllrll part_llrlrlrrllrrrlllrlr

theorem part_llrlrlrrllrrrlllrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b6b518e3a63726b4e666cd0c6dd486f13835a8e572e44d671ad3874e1c6ad98b31b362d365d3a35ad0741ad34da6b435b1ab6683e0d6c74e1c9c3669b3616a6d63b43666cd81ab58b4e9d86b5806ccd9a395d33903572c56b4ce95a6b439c726ce3a60d690
  decide +kernel

theorem part_llrlrlrrllrrrlllrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1acd9a33c3a6735a1ad8d9a6cd80d69673366c2ed40da5b366275ac472e9d86d43b20d99cd1a6d356b06da3c3b1e61ad37301ad4ccd9c74c6b4d66cd01cb98b666ce13a5b33662357638d99ccd06e6700f2669ad693c8d872bb499c83ce1e711e4f43666ce6136c6d86b5861e63d3a0e66cd8d9b826d8ec3666ce0c1b4db0ccdb16359b0db1b61ad619b36331d3366338e9580dad62c71e4b46b5b1a70f28eb499c87526e4d366c666b0dce26cc6cd8ccd660dc9b46cd8dc80
  decide +kernel

theorem part_llrlrlrrllrrrlllrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrllrrrlllrrl part_llrlrlrrllrrrlllrrr

theorem part_llrlrlrrllrrrlllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrllrrrlllrl part_llrlrlrrllrrrlllrr

theorem part_llrlrlrrllrrrlll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlrrllrrrllll part_llrlrlrrllrrrlllr

theorem part_llrlrlrrllrrrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1f2c71a9b6963a3947522e93a96cb671b60eb8c36d2c70d67335a7381ae6781ad6c5e0f4b03574cd11e5764b911e95d7238e4522
  decide +kernel

theorem part_llrlrlrrllrrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrrllrrrlll part_llrlrlrrllrrrllr

theorem part_llrlrlrrllrrrlrlll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae62d99b3135ad623c98e99f26385b3636966a6c27a2d9a6b3611d2d6a4dd20e5ccd399cc27691da931b8b99ce1d8e372706d435b3688dcb3a6689e903a4d69b361ad366c1acd9875a6cd81acd8d69b30cdad81b38e8d9b1b90cd66b1ad35a1ad43674c5b36366c21ad366c35a6cd836671b38e83b36359ac0d69b361ad366c1b3a61b5a6cd80e59b1b9c1b2ce639c9b066b4d68da6b43669acd81e638d9b1b90cd66b1ad35a1ad406b37271a0dd266c6b99d31368d85ad49b33670b635b168db35a26e90d66c6b4d9866d6c1b33662d1ad62e4d9b1b36136b58830d5b316b33a566b09ad4b56cc474b96cd359b09da91e931ab998b669cc6cd8d9c1c36b36688dab99a27904eaf49620
  decide +kernel

theorem part_llrlrlrrllrrrlrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b5a4cd8d733a626d691cc2da4d9a6cd85e1ab58b1ad2d9b44db486b3635a6cc3a36b60d9a6cd85b8399ccc5b6366c274ad9ad106b4359b315cb38d8d6b169b46e93823a5ad649ba4795d6a4e344e0
  decide +kernel

theorem part_llrlrlrrllrrrlrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrrllrrrlrlll part_llrlrlrrllrrrlrllr

theorem part_llrlrlrrllrrrlrlrllll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1adc7361ce9c1c8f1c6b636ce0d6c6cec07b1e0369ad61cd6a1acdd1b0d9bc383761ce1b3761b01e78b46e97881ad366c35a6cd83666cd1ce393671cc0e5ad35a369ad00ee70ee09cb9c6cd86e3a6c1e381b68ec359b86cdd86ec072d6359b37403d7623b40da6cc73986cd8d66c39c6ce1b371c07678b473b17200e66c6e706cce636ce074e86d68eb4366c6b3606b58d9a7334336c6d61acd9a06ccd9a2d5ca4d69b31ad399a1ae60e966ccd674306ccce6366cd8399b331ce39b3035b31cb399a0ed1d86b358d69ad036ce1b9873398dce074e86d68dad0d9b1b360366c6b933617334e71cc26b4d6730f169b333983666cce81ab662da935a6b1ad3668700
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ccd9a36c6d8366ad98369ad1cda1ab36366b1b035ac66cd39b0e87336c396e0e9c763a035b1ab6619ad8d8d6c730d6cc1b2da4ec71b9c3a1b40d9b1ad87386b4e669ce3606da3c35b1ab1cb6366b01b33668d8db1e1ab660e5b31ae4798ec36ce1d806cd63669b360e6d0d69ad86d35b06ccd9b035b16ad989b63b0db1b9c0e5d300d6d2791b1ad2d6cc4d6b523660eb8767386e701bad39a07333b1e1ccce71cc0d74ec36a078f0f61e0e71ba3d80eb5873371c7386e36369c06e66b399a01b59ccd13d23936a5d4e398d9c78e0c756b447a71380
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrrllrrrlrlrllll part_llrlrlrrllrrrlrlrlllr

theorem part_llrlrlrrllrrrlrlrllrlll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1af31399ce8369e70b98366c66d8739c1b365b386d906cd8ec3b0e6b60d9abb0e5ae00ed3c5b0da762f180f386731ba3b0e760798bce18d67986ec3b01b670dd30e6cc7391adb2701e335a6cd1ad366c0374767072f0e1acf1d9c1bb406cf3837476703659ca763ce0dd9c01b3366c3b271c9b53b23c981b4f385d9b08e798bce10dc666cb1d4e4d8738f0cdc6639c74e4072b363659ac6c3761b1b53b21cec3760dda1b035b31ae50ec5e26ce33719874bb13b3617338c1acd8f30d96731b3600
  decide +kernel

theorem part_llrlrlrrllrrrlrlrllrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1e70bb18d9d1dc1b8ec0ec5e709ce8e6747700e9a6c6e9c1cdc3a68d9b64e0396b4d68d69b340d719b331cf0e6873366639d873606b663999ce390768ec35a6b46b4d680e6ba1ce71e06cdae1d41cbb0e39b3a0d9bad0d81ab663572878b935b16e330d762766c2d660d66c6ce1b2cd6399b01ab3635b26e46c3a399c9ce3984d69b3335878b4dc666cb06ccd99d00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrllrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrlrrllrrrlrlrllrlll part_llrlrlrrllrrrlrlrllrllr

theorem part_llrlrlrrllrrrlrlrllrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f1c3b713c8399ae4d66b0da733581f1c1b68ec399ba1b3746ec072d6359b3603d748f4037a70771d391b9d0723c672e4d66b835c9acd607c700
  decide +kernel

theorem part_llrlrlrrllrrrlrlrllrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrllrll part_llrlrlrrllrrrlrlrllrlr

theorem part_llrlrlrrllrrrlrlrllrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74cdd31c2d59b1b2cd6361c3b45b34d59b08e96b6626da4373a1d1ad9c374c1b46b358e563c66b1b2cd60d6b06d3574cc38d66e46c6b39b23561ad06b92d99b36135ab6620e669ccd16ec370dc70dd1bb06e360e6674cd074b9c731b38e61d074bc719b4e8e618eb521b398dce0d6a39b1bb837606ce9d86ec06da4e8e6396cd8c6da478e0359ad16cd8d9c371bc383573340d5ccd16e36a3c70dc6e1b563c0e9c1ae99a738e6180
  decide +kernel

theorem part_llrlrlrrllrrrlrlrllrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b938d9b1ad8d83b366d0e6cd80e5ad4d69b0da6d380da6e1b4d686ccd9a1ad9c73873636701b68f0d6c6c6b4d61b66e0db80366c6cd86b46e38e86d8e36c6d0da369b1cd86d078e39c6d1b4e35b03b1e1ad35a39c73835a6b46ce3603b1e1ace661b9b0ec369b1b3986b4da3a673800eb635a1f38781e5ad61b5a06da3a366c6b360ecd9c39b3603c5ad635a6c35a6d3806ce34d6b1ac366d86d86b586d8e35a0d6cd8d98e6c73306b66b46cd8d86cd8d9b1c07339c6c6ce360ec71ad35a39d1b8369ad1b38d800
  decide +kernel

theorem part_llrlrlrrllrrrlrlrllrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrllrrl part_llrlrlrrllrrrlrlrllrrr

theorem part_llrlrlrrllrrrlrlrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrllrrrlrlrllrl part_llrlrlrrllrrrlrlrllrr

theorem part_llrlrlrrllrrrlrlrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrrllrrrlrlrlll part_llrlrlrrllrrrlrlrllr

theorem part_llrlrlrrllrrrlrlrlrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7c9dc9e80de60e66cd8d9b09d8f0d9b1b37031ad366c35a6cd8366746cd37303ce0d69b31ad366c1d33a61e701d9b1b618f1c6cd8d9b08da72d8739721b363678366c7336079c1ad36730d69b360d6746ccf303ce00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab3598d730ce5cc5ae6239c731b38e706ad61b36366c35b1e3360d9c6d1b38dcc06b35a2d9c7386cd8d9c1ace66035c96b49d2d691ab5a2d9c78e1b8d8db27906cd98397334e66c380d699ad35a1ccd98674e3b1c2d99b311b8d9c366f0d83999d38e60da76339873b17630733635ce0d999ac734dc0399a6ce61ad46cd8d9b0d9b360e66d1b38e601ab662d9b3135cc5b3662399a738e61b51cec370d6b1b643b1d86ec1b8dc0d69c6e38da06b58b671cc6ce3a9c1ad600
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x73366c6d361d8e0f8e0da71b3366c39ce1b701e9cb4735c80d9ac73686ccd9a1e71ce1b36701cb5a6cd86b9356c06b3635a6c35ac3ccd399cc0db4786ce366c366ce1b9b003b4d98e721d1cb66c6d361d8e0f68f01e38d9b1acd83cd9b0db80ed35ac39ad0366b1cda1b33668771cc6cd9c07335b1b361ad366c00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrrllrrrlrlrlrlrl part_llrlrlrrllrrrlrlrlrlrr

theorem part_llrlrlrrllrrrlrlrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrlrll part_llrlrlrrllrrrlrlrlrlr

theorem part_llrlrlrrllrrrlrlrlrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7d68eb41cb6c6d8475c8f4366c6cb358733636666cb03da3b0369cb61ce5e21b36366c366c7336079d80768f0dcc7683c674e365cc6cb43b2791b66365cc0ed1e06d7623b4366c6cb398733636666cb03da3b400
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb98d69b83c5b35c0d59b1acb35c8d86ed0dc36b1b643c79c1bb06ed0d80f46770cd6c639c761d878ec0f386770c6bcc3ce0e71d87600d9cd86ce7986ec06b35c366e8dd01b3366c36a71cc6e3636c9c074e97236ba436719cc73636c1af0cd998f1b61cd803671cc6b3687339d8359cd06ccd986dc3b0f271cc6d4f23c701d2e4e66cf380d749ccd740d9bb0de06cd73386d9072ed0d760e738ec0d9bb435ac01b4f0d8e67874e0da369ac734d84d9ce1cd9c1ace6686d8ec79c1bb03674ec3c7980d6cc791b8e1b4b71c36c8dc7800
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrrrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ace70d9ce8dd80e5ae86cd9ba03666cd86ce398de1b1b64e039aec47686ce3366639b87343b19b38c6cd8f0ec39b80359cc6c6b398d6741ad86d9c3b0e669d33981ae4e6730da770b98399cc6d9c1b33398d6ce00e669acda361c6ccda6c27638dcc7433666cd847363670d9bc3836673343674e873b3839c1b4f31e61d8f3807366370d9cc35b16e3c1cb661ba8dc0399a738e61b46ec36371b0d9b86ec3780e666d938e600
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrlrrrll part_llrlrlrrllrrrlrlrlrrrlr

theorem part_llrlrlrrllrrrlrlrlrrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7c62f4e639b418d6ad66369a87c706d38d66c6b4d86dc3b03cd6a36b900eb9c1769c3396d363723c61ed1e00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrlrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrlrrrl part_llrlrlrrllrrrlrlrlrrrr

theorem part_llrlrlrrllrrrlrlrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrlrrl part_llrlrlrrllrrrlrlrlrrr

theorem part_llrlrlrrllrrrlrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrrllrrrlrlrlrl part_llrlrlrrllrrrlrlrlrr

theorem part_llrlrlrrllrrrlrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrll part_llrlrlrrllrrrlrlrlr

theorem part_llrlrlrrllrrrlrlrrlll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5a3b4366c6e61b363b1e03ce0da6b474e5a1b8e8d99e41f035b1cd9872d366e06ad98e573341e38d69ad1ad35a06ccd98e9e60e93b1d86cd8d9b00e9c738dc70e71b4f03b1e0735a36d0e671b986cd8dce03ce06b4d9b0d726cd83666cd8738e63671ce03b4d68da6b40d99b3587670ec1ad98d5cb41d8f0d66b1ad35a00d69ad45d8ec35a874ae9d846b3ab589c1b98e8d9b1b9833ac6d61acd9a0d6cc5c9d8ec368359b669acd84ed480
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrllr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b4d67330cd6c6c6b636706ad9835d2798e8db87435a0d5b336689b5c90d9ac6cd367306da1ad35b0d69ad83669b3606d2d5b3136c7987337381cce981b35a3366c6ce361b43674ce9c20d9a793360dd5ccd071d69ae463c878f334d9cc0dda839798ec356b077441caed4990
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrllrrrlrlrrlll part_llrlrlrrllrrrlrlrrllr

theorem part_llrlrlrrllrrrlrlrrlrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2cd639a6c36666cb1cd368399e4c3ad1da1b36359ac0d9c6e4733637306758eb43669b340d96cc73339c7219ad3668d69cb360d66cc1ad4b4d66c6b4d61b40e66ccc73c39a1d8cd718e71e1d873c06e63a366c6e41d8f0d69ad1ad35a06cb398dce0d999cc734da0e9b50eb47686cd8d66b01b34d9b0d9c7931bc38ec9d03a4d69b333961cb4d999b3306b38d99cc0d99b345ab9626b4d98d69cb360d5b300
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x79d4e1ce741c8f1c738d9e0e71d3703c780e72d4735c86cec39d8366ec360e673b06cdd86ec01dcb91d7206b9359b8369ab60db386e7073b0e70d9b380ed35a39cb403b7613c8771d38739c1c8768f0e673a1b38dba072e635c6d80f68f40d9cb51cd6873b0e70d9bb0e0d7473b06cdd86f0079e2e475e200
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrrlrll part_llrlrlrrllrrrlrlrrlrlr

theorem part_llrlrlrrllrrrlrlrrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cec396e0d6b0e6c6e1ad0d6c6cd366c1ae46d36369ad0d6c0e674c66ccd989b368b666cc435b1b46cce66878ce66cc1ccd98db1b60e674c39b46da1accd981b638dc7436366c7361c369ab661b1b36359b0e035ccd39c7307339c6e1b370738dc35a6c06b5ac39c6ce3c70dc6c6ce01b3639cc3939c6d3686cd9b41b33a7468e669b3980d5ac5b38e70dc6d3835a9d40767386cd9c0ecd8e71b836738e700f334d9a1dd1bc1b8e1cd8dc6e00db8761b339986d9b0db8369b86ce706b4da3c99b3806d3b0da366cd86e6c1e38d8d9e1ad003696ad989ad691b1ae62d9a6cd84d6b366236d2706e669ccd13d23d24da96ce398de1c73836a1d5ccd11d5ccc4e80
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrrllrrrlrlrrlrl part_llrlrlrrllrrrlrlrrlrr

theorem part_llrlrlrrllrrrlrlrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrrll part_llrlrlrrllrrrlrlrrlr

theorem part_llrlrlrrllrrrlrlrrrll : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e63b64db21cb6c6d8437b4783cd939b203c71b34d9b066d8ec359ac31acd8d69ac35b0e3666ce8670738d9b1b3613b1d86cd366c18d69b346b4d9b06ccd9c1e706b3a359ac33ce00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ae4e723666cc6e398d9ce03ad35b0da72d0366c6b361ad1d69ccd07a3c35a6e61ad36ce00d66cc733619cb98b99cc478e359ccc3b1c6cd8d730d9b1b39c03a71d1d8ec399a738da00dc9c6cd366c36ce1b6079ae46da073636c34d66cc73398d9cc0d6b4d9b0da6b601b339b0e70d9b0e66e1c733708d73368d9c73072e66c6ce7072e6371b8073359ad0e66ce35cc366c6ce0035cc5ad89ad691b1d33b1c2d99b384f45b336623a5b49e906d2e6731b33986d43ab588dab6689c366d16b3670d9b38359ccd072d69ae61c1d2e669ce39863ad480
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrrllrrrlrlrrrll part_llrlrlrrllrrrlrlrrrlr

theorem part_llrlrlrrllrrrlrlrrrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6f8e0f436d8db09ce39b1cd846d35a369ad0d9a731b3636703ce0d69ad1ad35a1b336741c1db2764396d8db08e6b46d721b36366c366c6b36079c1ad35a369ccd8366731b3636703ce00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrrrrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1accd8d66d46c368d9cc6e706ad60d6c7336586b4e66b306cd8dcc359b1b9c03666cd16b4d68e1b36399b0d9b1cce60e9c6e63a035ac5ae626b4b5b11ace668b71b1b64e86f0d8d6b1b641b339983a5ccd8d9c730e80d9cec37606cde1b06bcc39c366ec37806b366399a74e3981ad3b1730e9d8bb18396731ccd86ccce58e673406cd8d66d1b0da36731ce706b58396c6b33986b98e66cc1b38dcc399b1b9806ccd9a2e66cc4e5d3173366239c731b38e61ad4763b0de0de1b583b1d1e3b0738dc0f1c6d1b93c35a06ad9a2d9c79386e3636706ae6600
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrrrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b5a6ce1b4d983cc369e1b36359b0db3876076b91da035c9cd1b36359b0d9b386e6c06b5c9cb61b4e5ac06b4d8da6b0d66cc35ce398d9c7380f1e1cb6366cd839726e8dc00f35a36d0672d69b361ad3660f8e0738d69b1ad361b70ec0f35c8db40e6d1cda1b3366c1dc6d386cdc701ad726b3706d396c00
  decide +kernel

theorem part_llrlrlrrllrrrlrlrrrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrrrrrl part_llrlrlrrllrrrlrlrrrrrr

theorem part_llrlrlrrllrrrlrlrrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrrrrl part_llrlrlrrllrrrlrlrrrrr

theorem part_llrlrlrrllrrrlrlrrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrrrl part_llrlrlrrllrrrlrlrrrr

theorem part_llrlrlrrllrrrlrlrr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrllrrrlrlrrl part_llrlrlrrllrrrlrlrrr

theorem part_llrlrlrrllrrrlrlr : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrlrrllrrrlrlrl part_llrlrlrrllrrrlrlrr

theorem part_llrlrlrrllrrrlrl : start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlrrllrrrlrll part_llrlrlrrllrrrlrlr
