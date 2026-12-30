module

public import PeakReview.Proofs.MixM2.Part0009

/-! Mixed root 2, leaves 175644 through 193450 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrrlrrrlllllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b34d9cb0d9a73360f178c6b46ac6d8cd6d18e5c8d96729a1ab591ab5988d5b26b51acb5a668b436a751ab64a6d43a66cd8c735b1b381cce639c730766d0cdb4db0639b19b368c36751a6cea346cb3943ce19b66d0c79c336cd861ad96d0d35ab686367466ce8e40d969a6ad9a3556b4a2d6c4d60d9a6b1b36366846cd3668d69b3439726b46b1cd8ce6c635a395ca61ab546ad9886ad9b19a357330e56666cb4d94d5a8d619d2399ad4a0
  decide +kernel

theorem part_llllllrlrlrrlrrrlllllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76c6d835b34db03ce636b41ad9a7360366cd686cd9ac1b35a6cd8366b503d9b0ecc3b187b1d876306cd95ca6c399b2d365a396a0753a8d69b3581d4ea365acd439879c71a6a6cb4c3cb6363718e719b2728366c6ccd983a7561b43746d1a0ed8f0771b06dc738366ce6076c760ed36835ce366b41b366cc079c730b5ca6b34d71a371a6cb41b98e71ce391d8e366680ea5ccd5a366b4d40ea5ccce5395a3b1c7278cd9306b56a0f9c3b0ec639c6c6cc6ce3079738d86b6706b66c3a06cd8e5a9a36c6cd365a35a0795a8f3330da6b581d58f28d5acd50d980
  decide +kernel

theorem part_llllllrlrlrrlrrrlllllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llllllrlrlrrlrrrlllllrl part_llllllrlrlrrlrrrlllllrr

theorem part_llllllrlrlrrlrrrlllll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llllllrlrlrrlrrrllllll part_llllllrlrlrrlrrrlllllr

theorem part_llllllrlrlrrlrrrllllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d9b59b40d9b6c0fb0f07ce1ce39c1b36360f8d761b3603d3398799cc1d8d6cc077386c74ec39c3371c60f98dc3b1d87386c73a36303b331d661d699b0eb4d359837403bcc1b36d81bd7307d0766c2d74c6e603d39726cd8763c39c30776c39c73181e638ecd8da61d9c1d3a00e66cd86cd8e66c1b36366c366c6d06b58e386d9a3b0da6c36b46d6c1b0dd31b98753a1b54dac8e0e661b3666b43671b361acda0d69b1c6c39c73878f0e706e370d8dac6d861accc0
  decide +kernel

theorem part_llllllrlrlrrlrrrllll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llllllrlrlrrlrrrlllll part_llllllrlrlrrlrrrllllr

theorem part_llllllrlrlrrlrrrlllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7670ec3b18ece8668f1c7633435969ad2d1ad1ab4d968d9a0
  decide +kernel

theorem part_llllllrlrlrrlrrrlllrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f13b99c4ece26b5b10e767106a39ae87a1d8e70e7079c33ce18ece1ad686c7670d6b4360f670cece18356cb4e689ad2d95b2d446ba4d86e671365b34d3b1a235ab626ba90366cc6b4436b19ce361d3398d9a3b3437269a764dc8d83646bb0d98e6636761cce60e71a738d835c66e31b2d3946ab47635c368ec6b86c359a6a86ad991aae520
  decide +kernel

theorem part_llllllrlrlrrlrrrlllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b5d8339ce1ce0e99e4c75a33ad187a674c1ab69b1365b2b5a88d749a3cce26ad69cd11ad6c4d7481b363a2366c6cf0d986cd761b30738e639c7381e9c33b4e18db866db0c366d469b3a8c6cb3943ce3706c79c738361d6c33ad86367469b3a8d035d5269a6cb656ad44dd523583669a9b3635a10eb1ad386d3475b0e9cc1ce3639c6c1cce4d969a8d5a3c6731b3354356b235a91cccd359c731b0d9733439565b2d353953519a0
  decide +kernel

theorem part_llllllrlrlrrlrrrlllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrlllrlrll part_llllllrlrlrrlrrrlllrlrlr

theorem part_llllllrlrlrrlrrrlllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e4ece0f89d9c0ecec6731b2d36583674d8dcc6079ab51cd41e669ab472d3a50ec0fce3b1863b58ec0f94c7580
  decide +kernel

theorem part_llllllrlrlrrlrrrlllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrrrlllrlrl part_llllllrlrlrrlrrrlllrlrr

theorem part_llllllrlrlrrlrrrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrlllrll part_llllllrlrlrrlrrrlllrlr

theorem part_llllllrlrlrrlrrrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f67037b87a0eec3c36d1b6803f747803c9b91b59ac359acd8d681e38d9c371e1b0db27641db35b039c73a80
  decide +kernel

theorem part_llllllrlrlrrlrrrlllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llllllrlrlrrlrrrlllrl part_llllllrlrlrrlrrrlllrr

theorem part_llllllrlrlrrlrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llllllrlrlrrlrrrllll part_llllllrlrlrrlrrrlllr

theorem part_llllllrlrlrrlrrrllrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1db1d0eb3635836cd68e66cd81b366b03b638766c1d9ac6cd68366b40ecd8d6c1b5a6c1d69b43706cd9a6ccd8366c366ad661a0ece636c1d69b075b1b43b307670ecc35ad3366c1ada0ece1d1ad59b0d036716c9b2d91acd366709b36366366c6cd0b56a46cb4d96a3a4d669b336146acd63539694d9b174a1cb9368d999b24d9b31b345ab48e65a9b4b646ad49b34d8d9a6b0a359b19b29acd62d6940
  decide +kernel

theorem part_llllllrlrlrrlrrrllrllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e71e0ec5b3cc5b8dc236bc7106cd8ec2399ce398e71ce06cd9b0db0d5b26cd8b711b4dc6e16cd88366c6cd86cd8d9b043671ce39c39ce073398ec67631d8cec60d9d8cec60d9cec37605e38f1e826cda35a9b4d90b99cc477870bc7a1cf413b1c76364ec6d05b4da369ad420d9b1b361b366c11ad35b0e66c73398366c762ec4d872e4d8ec5d8c78bb106ce70b5b13a58e71ce16cd89b398b41b336366c6cc20
  decide +kernel

theorem part_llllllrlrlrrlrrrllrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b39c73878e7036cd86d86b64ee16cd88d6c9e70b66c41b36366c366cd834371ccd8e67306b6366cc3659b2e46cb939b16c83666c6cd8d986835b1b61cce639c7306e4d8ec5d89bc4366c7633b18ec5d88366b616b626b1b399ce82e67384da6b516b48366c6cc6cd8d9b046cd68d69b343666cd86cd8dc9b074b2d6c5a686cd366c20
  decide +kernel

theorem part_llllllrlrlrrlrrrllrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrllrllrll part_llllllrlrlrrlrrrllrllrlr

theorem part_llllllrlrlrrlrrrllrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6f38379c0ec7670770db360798ece0f386d9b00f47a1e70ed8d83ce1db1b00
  decide +kernel

theorem part_llllllrlrlrrlrrrllrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llllllrlrlrrlrrrllrllrl part_llllllrlrlrrlrrrllrllrr

theorem part_llllllrlrlrrlrrrllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llllllrlrlrrlrrrllrlll part_llllllrlrlrrlrrrllrllr

theorem part_llllllrlrlrrlrrrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ec3f307d80e7d80dce8e70738d9d86ce078e639c35a69acb64d6835a6cd1d6a06b9c6c3c66b4e60d9c738e61cce70e67303669ccd1b3566ad06d307670d738e0e5ad69b06cd3636ab6035b361b38e71b06e3636b360d6b180
  decide +kernel

theorem part_llllllrlrlrrlrrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrllrll part_llllllrlrlrrlrrrllrlr

theorem part_llllllrlrlrrlrrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1bae5b38da6c07b66c1ce36366b4d807d983b6cd80379c783ce266b9b1b9937388739b990366c7610f38c76e389e71e1357634e6d0873738f083a51b8e39c73873b036766c363b361b07b19d8c1b9d86ec1365cce6d08e65b2d9369b226cb56b4436e389b9d86ec11abb1b2763684dc5ab5369b2206cd9b0d9b083e718c79c783cf8a266b72b71c46cb9d86e16d8d93b1b421e5373b0dc20ec501e9e474e0b671a9b51cb9368d9b19b24d9b1b345b34b521b363356359b19acb073671ab2366ad90d59b1b36335600
  decide +kernel

theorem part_llllllrlrlrrlrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llllllrlrlrrlrrrllrl part_llllllrlrlrrlrrrllrr

theorem part_llllllrlrlrrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrlrrrlll part_llllllrlrlrrlrrrllr

theorem part_llllllrlrlrrlrrrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b9c366c366da1b383ce1e878c3b2b951f19a6ca86b4d9b06e386cc9d53cab43639350db35a1b366b41ad69b360d9ab641e70d9ae0e6d86ce07b1c69b334d0f63b0d9b1a3968366b1b3569a0e9d51b43746d468ecab547745a69ca86b4d686cc6cc83a9c6ad4a6d1ac6ad9a356b0d669ad34d86748d9b528d6a68367169a6a6cd6a34d4e658e55a1ae550
  decide +kernel

theorem part_llllllrlrlrrlrrrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e6d83ec0f631e61dc9c3b6636079c6e1ce361b8e3661a3ce39c39c7383a746c738d8360ead34759a9ab06c1d6ad0eccd99683a7474eb0c0db36d07d81cced98da1ec6d80f38e70e71ce0e9c6e1ce360d9879c738738e706ccc1d669ab50f336359a83a740ecd8cdc716a1d9b86738d8cd9907663ccc3ac759a1b00d9b1ab4d9a1b363a1b34d68d5aa35b11ccc6d9936cd239d0dd13a6d1b1b2346cd8d9b0d9b1ae4359b1ab3586cd8e0d998db3589b691b53686d536ac386d8dcc37437446c0
  decide +kernel

theorem part_llllllrlrlrrlrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llllllrlrlrrlrrrlrlll part_llllllrlrlrrlrrrlrllr

theorem part_llllllrlrlrrlrrrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x766c38e4d9ab51a6a3656a8ece35b07361d8d1d8cd3650d695d296cd2d35b14d50
  decide +kernel

theorem part_llllllrlrlrrlrrrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4e3726c3b1b31b663660e71b1ce3983b19b631ad1cab4770ceba18ec66d8c36666a72a1ab6661aad6923669b346cb6686acd35a69ac33a43573346b51ab564a72d43c6cc6d98d9878eb1b3c06ce3670e71ce079c33ce18ed8676d0c35b466da31b2ce50f38679c31d68ceb46366d19b3a8c0d7549b1a6cb56b44d7548d60d9a6a6cd8d6847333998d999b330e66c738e60f19b8c6b472ac76c336d863c66e30d96729aa1ab591aad6921b93634db31b4c6cc365ccd0d95696acd3654d4668d5a9d46ad64a0
  decide +kernel

theorem part_llllllrlrlrrlrrrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7670ecd83b361ad9b03b8e1d9b06d9b0d6b40ecd5a6a6cb350e7339365a6a06d99b541d65ab4361ec71d8c6b43d8e390daac6b95a9a0e9d1b50d9ad4683b8d876c6c1db46d83b4da079cd6368e69a1bb19cc0ed64da83d8e3916cd969a9ab4369ab4d968d5ca074cd9b540eb54d6a1e1ad5cacd0d80
  decide +kernel

theorem part_llllllrlrlrrlrrrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrrrlrlrlrl part_llllllrlrlrrlrrrlrlrlrr

theorem part_llllllrlrlrrlrrrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrlrlrll part_llllllrlrlrrlrrrlrlrlr

theorem part_llllllrlrlrrlrrrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7a79b1b80db36b5a03f09dd98e71b076cd9c03cce45ad98d9b4d806f636cd07b03ce39c7383c78738e7036661d738738e706e36360799c9ad343d33a60da7600dd3b38d9b01f760c79d361b6c03f09b9b1ccdc3660ddd86ce03cce61e67306b6635b4c00d99b361b36366c1b38d9b0d69ae41d3669b346ad0d9b306f0f0dc6e0dd1b86c36b4d1b5a686d3686d36c3836d49c1b3366c3671ccd83733639c366c1b4d6b1ad03c786e3c1b8e369b06e3c371b8366c1b9698dc80
  decide +kernel

theorem part_llllllrlrlrrlrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrrrlrlrl part_llllllrlrlrrlrrrlrlrr

theorem part_llllllrlrlrrlrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrlrll part_llllllrlrlrrlrrrlrlr

theorem part_llllllrlrlrrlrrrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b636760dc6ab59a0da6ce8730f1b86d3a1b630d9b2d9a1b386ce8c6cea3350eb636c1ad669ab1b4d35981db1b60dab5681b5a6cd839c6ad60dacd9a1b381ad9b1b3360d9ab6435ab59a1a366cb661b4c6ce20d969b2d46b526ad6629ab562d46b4ad1ccb53996c8d9a6cd13669a6cd8d6168d5a6cb469ab5928d66b1a7529b4a0
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x770db83b1d83b1db0770ecd681e3b0ec7603cc770798e6e079c3ad36c0f387669b603b1b6c1d8d6cd80366cd8e66c1b635b0d66b1acf1720d9b1b361b07369ad0e6c6ad9a1ad68c1cd8d66cd0d9ac7336686ad46ad988d9b46cb668b41ce399cc738e60d9b1b3661ad93b16c8d6c9d8b9c41b3366366c6cd8360d9ad36686d36c366a72cd960d9b1b361b0369ad1b34e66c1b38d9b0d9b1cbc4d8359a73a2e93583669b33611ce366b0d9ac6cd98751ad480
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrrlrrrlrrlll part_llllllrlrlrrlrrrlrrllr

theorem part_llllllrlrlrrlrrrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7633ec1f03d8787d6c0fb00dce35a72d0738d9b361b3639c6c0d9ac6cd399a0769ad90d9b358d66b06ce0738ec6cd1d8d836731d4ceb1c0e71ccd93666c86e39c356cc0d6a7a1b06e6e1ce0dcd63a70366ce70d9d06e359b1ad380e66c733986ad63596a6ccb506cd8e0e678da39c1ce363ac747381ce399b26cd0e6731b34da606b358dab50d980
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrlrrrlrrll part_llllllrlrlrrlrrrlrrlr

theorem part_llllllrlrlrrlrrrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b98dc3ccd3a1d9a9ccd40db1e1d63ad40ece1d66b07699b360d6b541d9c38ead6183c9d9ac741e4eb381d9b1b0eb3583acd8703716ce26cb646cd363668d99b46cd826ccd98d9a3671b360b556b4c46ce2d936716c8d69a6cd3613669a9b3635a1686cb4d96364d65c94d59ab469d4a1cb4d8d99b31b24d9b1d16cb648d9b17326cb691b3636366c6b09acd8d9a366c6cd82d56cd24359b1a9ab2c6cb4d96364d96940
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e71e0ed8dcc9b9c439b990762d0e6738e70e7381b63b0d9b1b66c4db886cd8dce26e710366c6cd86cd9b06c0dc67639c39c1b3b19d8c3d33a60dcec37609ab9a73684732d6c9b4d91365ab56a21b71c4dcec37608d5d8d39d09ccb65b26d36440d9b361b3611b398dcc39c738738e7039726c7633b18f17621cce63b19d8c762ec6072d9cc4dad237526365cd39b4272d9cc46cb56ad44dc81b36366366c6cd820
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cce71ce1ce7036c71b36a36cd89b9b84366c6d9c4db3620738d9b0d9b0d839d1ce39c39c7381b3635b30db26d1b64db21b4da8dce26d903666cd86cd8d9b06c0e6731ce70738e70e71ce06cd8ec67631e2ec439cc7633b18ec67630365b39a26d6c46ba9361ab9a73684d96ce62365aad96a26ea40d9b1b346cd8d9b046b4d9b0e66c738e60d9c6cd86cd8f17626c1b9334dad89b46b06ccd3671ac20
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrrrlrrrlrll part_llllllrlrlrrlrrrlrrrlrlr

theorem part_llllllrlrlrrlrrrlrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x763b0ec79c6cd81e63ce366c03d3ce0e9e700
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrlrrrlrrrlrl part_llllllrlrlrrlrrrlrrrlrr

theorem part_llllllrlrlrrlrrrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrlrrrlrrrll part_llllllrlrlrrlrrrlrrrlr

theorem part_llllllrlrlrrlrrrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7a3bb38d6c037e6037370e781b3678e1b3b01ce3639ce1b86e8b664d9720e669cce61acd98e5a6b1b2d35a01ce3b1e1ce0e71d8e8ec703ab4738e63c730e65a9cb41ad8d66cd1ab35601dad9b078ec39c369b1b8b99397203738c6b9c61d8e71c6b4d8366c7334e66c365a72d400
  decide +kernel

theorem part_llllllrlrlrrlrrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrrrlrrrl part_llllllrlrlrrlrrrlrrrr

theorem part_llllllrlrlrrlrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrrrlrrl part_llllllrlrlrrlrrrlrrr

theorem part_llllllrlrlrrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrlrrrlrl part_llllllrlrlrrlrrrlrr

theorem part_llllllrlrlrrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrlrrrll part_llllllrlrlrrlrrrlr

theorem part_llllllrlrlrrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6f4787a3c0ff607e07e0fd01f60f5983e1ecc0f6347b1a879a3cd99801f8f0f1e0f70787cdc0f80f6471e8e1da38ed47007f60f0fa8ecd8d981e766c01f6e1ad83b81f38e707681ecd8d1d43d98e801ec3e8f0f1e0eb1d1d63b0399cc72e6039e5c9ae4683d3d4ea1e9d074e8374e8d803733987cb93c678e0d69ad03f10fcc79874e83ce3037519da6039c7cfd383e03f31d873831f638e4798063ce3d9b0ed079c1ea74383e380fd8c79c1d8e0c767327900
  decide +kernel

theorem part_llllllrlrlrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrrrl part_llllllrlrlrrlrrrr

theorem part_llllllrlrlrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrrl part_llllllrlrlrrlrrr

theorem part_llllllrlrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llllllrlrlrrlrl part_llllllrlrlrrlrr

theorem part_llllllrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrll part_llllllrlrlrrlr

theorem part_llllllrlrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d4d6a39c75a8e46c6d26b6363b47334e71cc3a0e6e43673a91b06ab6969a0dd48dab696263669b361ccce71a1b36363b361b8dc39c371b873703566cd3035b1b1d8d56e34d4435a6c768e6673311b683d707c1ee0f81acd68d8d99ce39c1b3639c7381b34b6690d9b1b1b99a3738e60d68366c6c6ce6366cc3a874e369cd1036b499c9cd99d61a36b88dc986b4aacd6b15d29ca981cea3699a6cd36ea269a8754875336c669ccd3696b526986b523720d5aa9ba2b4db459a6a0
  decide +kernel

theorem part_llllllrlrlrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x74f238dd136359b31b335a686b35a1b89ad35a8a73a2b43cc6b69d073a26b5356b30e47a34e46ccdc5c9a39a6c6d3634db18e5a0d69acd5837299ac6d94cd984d6b1acd966871acd5688da6b58786b526e8a0
  decide +kernel

theorem part_llllllrlrlrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7c9cb983bc38db69b48781f0f1da39c0db836761d8ed1ce3670d6a078dce90366d2d1ad1b4cd1b366c66b48d72c36b49a6c0372db270dc9ab940fc6da72d9886f07b0eba46d99ce0e7036e9ad201b4e71c7d43ce439c0f706cd68ecd86ce371b0e66d301f0e6c768e5c9d01eb836d740f87b80d9d86e3636c6c35b1b2d906ce70d9c6ce1b01da366ce1ad436cd98e836b49b90dacd98738d8ece0d9ad06d68d9b1d9a1b3078d66d1c8dada20d696b49b3662b5a51ad51cbc70ea35a4d99b3456b5628d9b4a80763e8bd1c1b663c8e71b1b48d66b5386ad900
  decide +kernel

theorem part_llllllrlrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrrlrl part_llllllrlrlrrrlrr

theorem part_llllllrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrrll part_llllllrlrlrrrlr

theorem part_llllllrlrlrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd39c5c9ca366c738d39c4dd1720db0d56b395135a6b5168d99aa6cd4754aab6695a9d2a6aa1c9ca6d5a8e8a3b866c738ce718e9c5b88763c3a639b1cd81ce3a86cd37169ca3669cd8e60d1b339663669b34d43939b5446b636c9b1b2d351ab3551ce36b26c366b04d6ab99a6a236a6b471cab34d5699a89cba40
  decide +kernel
