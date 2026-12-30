module

public import PeakReview.Proofs.MixM4.Part0070

/-! Mixed root 4, leaves 1394856 through 1414840 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrlrllrrrrrlrrr : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x799b0f0ecd8d9b07b3603b1d6c1cea0d9b361b3366c1b8d99b3606cd9a3b303671b1b1ac6cd8d8d98d686d8e2d366cd86cd986b41b363366c6c358d9a366c6c9b36366c1ad396c06cb35a5b0d59b2b40dcec370da61b34d63669b1b0e9b36360d9ad1b3586cd98d9b076c366c6d80d5a9b34d9b06cd8d366c6c1ce8d9b1a6cd8d9b00d99b361b1ace70d661b334cd99b300
  decide +kernel

theorem part_lrlrlrllrrrrrlrr : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrlrlrllrrrrrlrrl part_lrlrlrllrrrrrlrrr

theorem part_lrlrlrllrrrrrlr : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrlrlrllrrrrrlrl part_lrlrlrllrrrrrlrr

theorem part_lrlrlrllrrrrrl : start.l.r.l.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lrlrlrllrrrrrll part_lrlrlrllrrrrrlr

theorem part_lrlrlrllrrrrrr : start.l.r.l.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ba2cde4f2396c18dca37326ced19d8c1e366c3b83b1c359b44e71b8d879878d9b1b360f381b2cd9b0d671b3601b7326cb3b19d8c0799373361e1d31ae3688ee640
  decide +kernel

theorem part_lrlrlrllrrrrr : start.l.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrlrlrllrrrrrl part_lrlrlrllrrrrrr

theorem part_lrlrlrllrrrr : start.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrlrlrllrrrrl part_lrlrlrllrrrrr

theorem part_lrlrlrllrrr : start.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lrlrlrllrrrl part_lrlrlrllrrrr

theorem part_lrlrlrllrr : start.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrlrlrllrrl part_lrlrlrllrrr

theorem part_lrlrlrllr : start.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrlrlrllrl part_lrlrlrllrr

theorem part_lrlrlrll : start.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l (by decide +kernel) part_lrlrlrlll part_lrlrlrllr

theorem part_lrlrlrlrl : start.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d63935a6d0cb655ce3a3349cacd6c7146ae4b53a9d1a74ea361cb911d4ea1357334716ae958ea3959b36368b46ada65836b54e8235a6d473a1a9ad38d6a750e5c85ab92d64db2791a74db2361ce8cdc618d56a6ba4f234e9d1a236a93596a6e8d8d9c2e591b3364b964da9ae646c74dc8dc174da8d8dc7086b3658d69b2b5023a6ae50
  decide +kernel

theorem part_lrlrlrlrrl : start.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1f5a17ad097a9c28e5c9cb91b33596b23666ad43366b2d646cd6a18d99acb51b335619ad68d6b50c0
  decide +kernel

theorem part_lrlrlrlrrrlllll : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8ccd998d99b8e363586b358d70dc6d86c6ccdc706ccd981d63b30763cb9363960d86da36371b0366674b1b6366d3839d0e761b0e5b52746b93039d86c74eb419b38c6cb5936a3671a6ce35b0dc1b38d0d6c6b638d731d0d731d0357266cb935721d334db19c8e6c6c7638de039c673c3700ed36361d69a0da746b646c1cce8cd9c635ae346e706cd99cd81d63b06ae5636a355ab933439680
  decide +kernel

theorem part_lrlrlrlrrrllllrlll : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b6370d98e71b36c1b36741b2dc3960da6c9b634733670dc6c730d9b636c1cd8dc03669b61b36366c36746b606b4d69749b06b3636c71b386cb40e669b39c36c366c1ccd8d9ce1b8d86d8d981cce71b86cdc0db343719a738d9b0d9ce0e59b00
  decide +kernel

theorem part_lrlrlrlrrrllllrllr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74eb0d9b1b8dc1b36371b80db336747383669b8dc03ad987359b36c07663738d980d9b1b8e1b3635b81e3c398d6e3606ccce71b0d9a738d9d80e6c9ce1d31ce8e6d0e6e806cccd9c356d3360db346d39c370dc700ec761cb91b39b0d9b81ce8d9b31b8dc1b36371b8073a366c6cd86cd8e6c0eb71cc3999b8dc01b8e39335c69b8e390d9b1ba39c1e36366ec06e36d839e0f1b87380d9a6c738d86c6e639c6c3b1b3606b9c730d99ce39c0db61cd86e8db41b6c36d83c6d800d9c6cc674d68d8e6d1b0c738d39b1b0cd66c731ad3639b41b06cb5a4d5b286cce4b746c6e38639c6c6e3619b4da374369b46e0d0d5ac9acb667240
  decide +kernel

theorem part_lrlrlrlrrrllllrll : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lrlrlrlrrrllllrlll part_lrlrlrlrrrllllrllr

theorem part_lrlrlrlrrrllllrlr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b3339c9b0dcd1b9c1ce39c39c6e039e19ad8d7074e8d99cc73639c035ad1b2d6397239721ab5a365ac7320d678cce731b06ccda70ec71b1b370d9c0756b435ad1b2cb5c672c035b26cb5a4731ad365b239d035cc7586b66c3686d66366acd43a707638e9b60e9b561b80
  decide +kernel

theorem part_lrlrlrlrrrllllrl : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrlrlrlrrrllllrll part_lrlrlrlrrrllllrlr

theorem part_lrlrlrlrrrllllrr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x765a356b46cf0d68e71c6e40dd96836758eb41d83a6b46c6e8e0d9b386cec1b8d8d9c1d9a35cd8366c6e1cd8d81ad9b0d738366c6e1cd8d83a7661b36366c366c73601d8b358e6c6e1b8e1cb90dc71cdc1b3626ccd91b398d9cc36731ce60dc6c6ce01ad36e19b6363c43c6738f0f11e63b0d9b1cda1cd8dc03d8b3961b2d39c6cdc1c9b38e406b64d972d239b435a6b646e80e9d86f21d36a8d706ce371c1b8e37386d83b1c6e70db03669cd9c39c87398da3b1cda36c1cdc700d5a5b8e2e64d1b32e534d9b1b86738d89b8c1b568e3599b8e2d9936035cc733c70766397398da06b95a4d65b8e2d99343a5ae56900
  decide +kernel

theorem part_lrlrlrlrrrllllr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrlrlrlrrrllllrl part_lrlrlrlrrrllllrr

theorem part_lrlrlrlrrrllll : start.l.r.l.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrlrlrlrrrlllll part_lrlrlrlrrrllllr

theorem part_lrlrlrlrrrlllrl : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8cd4d69d1b3366635986b4e8d5a9a8749b4cd0d9a6ce34e9d182
  decide +kernel

theorem part_lrlrlrlrrrlllrrl : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72d34d968ecc6ce3639c0dc750db1ad351356a9ad468d6b361b61cc8e9b3634d9c1e5b363606b1b2b4e5356e289b2e71c6c34e6b1cd86cd6c1b68dc1acc35a99b8ad43972a4d66ce36c39706e51ad6c20
  decide +kernel

theorem part_lrlrlrlrrrlllrrrl : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d936cd8371b1c9b370db46e037334d9399b386b8d700e9b38d91d5b20d9b1a69b51b34d93666b4135b361b339b06e3636c6db03671b39c074eb0e6731b4d9c1b39c366d01d93b34366c6e8d86cd8dc6e036ccd36761b8399b31ce3676007398d8dc70d68e6e31ce4366c6cd86cd8d9b06e336706cdb0e639c6c0d9b1b8731b26ccd9c6c1b3636359b0e71ad1b1cce366c00f1e1a6b9c6c1b1d8db0e6c364db1cd9b078db035c86b99a33a6c6e1e26a1cb6649acd8d9c69ce360d738d0da46d9c36cc336c6d873c1e36c3706c3973a361ae71b06c6d6c3a6b60db1b60db61b6c1e36d0396839c5b8cd989b52e71c698359cd346cce6c6b4738da06d6635b3500
  decide +kernel

theorem part_lrlrlrlrrrlllrrrr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x733396c36a76435726cd366c1ce34e71ce0359b474e6683666b5344d99b361cd8e6c371e0e71b86d9c06cce4ce731b435b386ce70738e70d6cd80759cb1cb835b1b33598db2035b26b469ad4d96c8e70366e1d1b26b56a36a346d8ea3b1b43b1b5687380
  decide +kernel

theorem part_lrlrlrlrrrlllrrr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrlrlrlrrrlllrrrl part_lrlrlrlrrrlllrrrr

theorem part_lrlrlrlrrrlllrr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrlrlrlrrrlllrrl part_lrlrlrlrrrlllrrr

theorem part_lrlrlrlrrrlllr : start.l.r.l.r.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrlrlrlrrrlllrl part_lrlrlrlrrrlllrr

theorem part_lrlrlrlrrrlll : start.l.r.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrlrlrlrrrllll part_lrlrlrlrrrlllr

theorem part_lrlrlrlrrrllr : start.l.r.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x79c66cec89b3e5a6c1ccec03bb47135d9ce1b83d4eb40eb9878035d989d90d66cc6b661bc4da7474e71b1ce06d68db2874ec213b367a68376075db0f63c0f631e9d806d81d9cd3cc3c1d983f4786e1a3e3806ccd998ec761e3a366c0d9b1b331f0ce63672d9c6e1b06b5a6c35cd8d9c371c6e01d68f43b381e3e5a6c0d980e733c31aced19e461d8eb26b27671cc6cd81ce3ad8e8d9d01d5c8d9723b39366cdc01d66b0eb583b476800
  decide +kernel

theorem part_lrlrlrlrrrll : start.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrlrlrlrrrlll part_lrlrlrlrrrllr

theorem part_lrlrlrlrrrlr : start.l.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3658f8cd366c0ecc9d683666c4da6d1e5878f330ecd8dd806b6365a366c6b4d03659b1b335c9ac1ab35a61ac9ad3966c3999ac74d68d8dd1c368366b1b35a0367334d9b0746cd626b635a8e6b473681b2cd6358eb33661d5869bacd0d874e3371a1ccd366c0d5b1b356c36e0d3a65b303669b36135ac72ce58e587333668eb91adc6e06c6e3874f234dd18d9b1ce01b4d69ac3669ad35a00
  decide +kernel

theorem part_lrlrlrlrrrl : start.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrlrlrrrll part_lrlrlrlrrrlr

theorem part_lrlrlrlrrrrllll : start.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x75d316d23d28b6c99b4c76963c8d99b38d8e475c9c83a6750d9cc6c1cb399b386e1ba4c1b35a746b4e0d6d38e40
  decide +kernel

theorem part_lrlrlrlrrrrlllr : start.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b4e369c371c8d99b4d8e47661cb363671b361ad8d83ad3a369c074cd99b4d1d981b38d69c367307368dc98366bb13a35a706cd72746d303b319ad8d6c71b3a1ae70e83b3606bb3186cda70d6c1ae4d730d74e1d06ce70d6c398db0e66cd686ccd9b0d9b039726d1b3635b0d99b03671ad87336706cd8d8d9ad81b5a6b4366c6cd86cd9b01ae63a364d6c74399b335b06cd8d8db403a59b638c6b9c87653b06b98da3939c8d66cd86cd86cc739c0d9b3636346ce6d380396d8e26b6646da62e66ce1ad863c96cd8db086b4e35b326b941b38da70e5b38074ba4f4b919b335a6b986b6360ee41d2f4b461b3a635b039749ccdc70e5d8c3a66b953a86ae5a00
  decide +kernel

theorem part_lrlrlrlrrrrlll : start.l.r.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrlrlrlrrrrllll part_lrlrlrlrrrrlllr

theorem part_lrlrlrlrrrrllr : start.l.r.l.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x769c6d383b363c6763ae3a0f600e71d6740ecd8d979c360766c7968ecd9b03d0eb636876cd681d8ed6c0073d23b3d85e300f4b5d8c5af1885b4cda635b1b4c35a7b0d8f621d68ec366d63661dc83a67643b4786d6c3a1da33b20367a369c1b3d1ad3b200
  decide +kernel

theorem part_lrlrlrlrrrrll : start.l.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrlrlrlrrrrlll part_lrlrlrlrrrrllr

theorem part_lrlrlrlrrrrlr : start.l.r.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8b667a4783d88e5b3a4ec1e43c5ba4e1ec47668b69d2e9361d983d9a20
  decide +kernel

theorem part_lrlrlrlrrrrl : start.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrlrlrlrrrrll part_lrlrlrlrrrrlr

theorem part_lrlrlrlrrrrrlll : start.l.r.l.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2ec4d72365ad26b51c9d9359cccc3d06cb64356738bc4d60d9b19b26ccd69a3666d343a4e661ace719b20
  decide +kernel

theorem part_lrlrlrlrrrrrllrl : start.l.r.l.r.l.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad8e5a3a9e4366c69b3639b0738d39c6c0e66751b3393c71a0eb4d1356b4738e6c3968dc6c6e41b3333666cb0d9b1b3873639b81e3c39c36ce01d726c72c35b1b2d64da035b26d1a6b4d6c8dc0db1c726b5a3a8c73a3a70e9b56870356a6b4d9b06cd8d366c7381ba8d9b1b26cd8d9b01b5366c68ecd8d906cccd8d669ad09b34d9b0d9b1b60d99b8733703ad1d686cd8db0d9b1b80d5b361acd9b06cdc371b0d9b1b36c073a8d9cc6cd86cd8d9b00db19b386c6cd1b63636c70d6369b06ce3636364e6c8d9b1b1cd86cccd601cccdc70cd9b19b6386c3666e35839c65b3634c6b668356a713671c66d8d8d9c3473c3636e30d367361b361b36c3706b06b2d64e96b321ad6366cd0e6d00
  decide +kernel

theorem part_lrlrlrlrrrrrllrr : start.l.r.l.r.l.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ad4d8d9b1b1b330d6c6ccdc35b1b0365c99b35a1b34d39b1b83666e3603ccd8766835a6d1ad91cc359a72e8c3669b1b336361d366c6c1b36366c396c36cd86cd6366c06ad35a6cd8366c69b6360e746cd8d366c6cd806b93358d99b361b30d569b34d81b2b65368e5729b4365b319b2d98c6b66835a71ad380f2d3919ad8db1c6d86cd8da0f2d3681b3ad391873369c366c1b4da372706cd8d9b0d6366cd86cd8d9b0369c669b8db0d60d9ad1b36686ccdc1b66c359b361b36606cd8db0d368d9b361b366366c036659b32d1ad4da1b636336366c6c69b43a56cc9ada0395ca6b51b638b6c7135b4e21b3635a6b41ccda70dc80
  decide +kernel

theorem part_lrlrlrlrrrrrllr : start.l.r.l.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrlrlrlrrrrrllrl part_lrlrlrlrrrrrllrr

theorem part_lrlrlrlrrrrrll : start.l.r.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lrlrlrlrrrrrlll part_lrlrlrlrrrrrllr

theorem part_lrlrlrlrrrrrlr : start.l.r.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d3ac9d6c1d8ece35b01d9723d36c0759acd83b580d74bc63c4e746cd366c1e7606d68f00e9e8cec76b41e0d9b1dcb43607b67067c3c1e33d61878e5c3b36c0ec766d03a6cd8d61db307963b366c0035e63d3b03c783d913a7b18793d21eb1d3839c7596a01d5d68f09ce334ed3636781e9da07599cc3d400d9726cb91ab365c87638cf84d9f603666b46ce70d9c1ab8d9b07389d93b360d6746b639366c0f4ec01b336635b30d9e26b4da35b1ab60d6746d43a7440
  decide +kernel

theorem part_lrlrlrlrrrrrl : start.l.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrlrlrlrrrrrll part_lrlrlrlrrrrrlr

theorem part_lrlrlrlrrrrrr : start.l.r.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4ec6ccd83666e90db1ac738d9a6f0e03ad1d83569b33b619e46c1b359d21acf271b26e8e075b23b035a76633b2d0d8d9986b4e67466b8c1b3a5d23674ba906b358eb1e61a6f2d0e1ab660d66b1d38d37470e666e380758ea3b1d80
  decide +kernel

theorem part_lrlrlrlrrrrr : start.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrlrlrlrrrrrl part_lrlrlrlrrrrrr

theorem part_lrlrlrlrrrr : start.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrlrrrrl part_lrlrlrlrrrrr

theorem part_lrlrlrlrrr : start.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrlrrrl part_lrlrlrlrrrr

theorem part_lrlrlrlrr : start.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrlrrl part_lrlrlrlrrr

theorem part_lrlrlrlr : start.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r (by decide +kernel) part_lrlrlrlrl part_lrlrlrlrr

theorem part_lrlrlrl : start.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l (by decide +kernel) part_lrlrlrll part_lrlrlrlr

theorem part_lrlrlrrlll : start.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e4ae71aba536a1e44d5b98a355d29d46b98e2b5a6cb51ad44e956b64e886ea705ad98e2e66cd86d84e95ae6388d9b1ad3586cd9b05b36366c3671b3609b3366c3730b66c6cd86cd9c10da9c74ad73193574a09ad572a7438b5d29c6b6638b99b361b61395b98e21ada9c10e5b7453ca0
  decide +kernel

theorem part_lrlrlrrllrl : start.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7e9325cb5729d08bf245e9763589f4417a52eb4b4e542766b470f0f49e0e6cb4e61d5b31ec0730f49ec835cc65b358d8e474ada711ad8d8cd369b361e1a3669b1b1ce26b668dac3c41d4ea07d6b13e0f81fa44752d7315ad8da391e990f480
  decide +kernel

theorem part_lrlrlrrllrrll : start.l.r.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1eb63973381e874f03f893ab5a3c83d03c9729b3366c35b3835b31c1d6cc5d21b38e36671b38396b63a0d9b361b61a366c733986cd8e66c1b3635a6b0e66cd80e5d8e16d8a6cd8d9b0e5b360e66cd86d01f252f25c99b38d9b0f23947c96a037ac5e21dac366cd1b60ecd8d6c0db61ad8e1da703ad3686cd8d9b0d9c6cd81d9ad1b3366c0759ad0d9a6cd86cd9c0ecd6366cc035b1d1c9e3a474ad86cd366c359b360d6ce1d0eb586cd9b0d730366cd1ad8749da35b1c00
  decide +kernel

theorem part_lrlrlrrllrrlrl : start.l.r.l.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3c8e70eb1b36366c366c6cd81d9b1b3366c0766366c6cd873366c0ecd8d9b3407969b90d9b1ccd86cd8d9b03acd9b1b3603ad35a1b36366c366c6cd81d9ad1b36366c01b34d9b0d66cd8399b38743b61b3366c35b30366cd1b3586d89da35ac740d9b1b361b363986cd8d69ac39c6c1d69b2366c6cd86cd8d81b36366c366c6cd83671b361ae60eb35a1b36366c3666cd800
  decide +kernel

theorem part_lrlrlrrllrrlrrl : start.l.r.l.r.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3358d9c6ce0d9c6b63583671ad3686b6435b1ad1b36366c1b3635a6c399b3603671b3358759c1ad9a3a1b36366c366c6cd83671b361ae6039ce1d87363a1da6d0ed839b361dc06ccda3666c366c71cd9c1ce339cc06b998d68e566d8da31acd9c60d969b38d981cbb1372399cc798f0ec703999b1acd86d36369c371ce0d9c66cd81ad358e719b31b35806d38d9c39ce1d87363a0d6c6b46cce6c359b035a69ad4d9c1b2d990d9b1d8b61b3639c7381ad363999b346cd8366c6b4d680396ce1729b36366c35b3836c4796ce1d1c86b4d68d66cc6cd98365b235b3193666c6d38d9c1b36366c1b38d69ad0d68396b63661d46d29b363671ac3671b360d9ad1d00
  decide +kernel

theorem part_lrlrlrrllrrlrrr : start.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d69c6ce399cc0e3d68f3381e0dec5b623678c19da673398e6730383cb66709d69ad1cb6701f58f20768f4c36c71b3873638e6e1c1d8ec359b36036b4da366c76303e2e671ace0f621d69ad1b38e66c00
  decide +kernel

theorem part_lrlrlrrllrrlrr : start.l.r.l.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrlrlrrllrrlrrl part_lrlrlrrllrrlrrr

theorem part_lrlrlrrllrrlr : start.l.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lrlrlrrllrrlrl part_lrlrlrrllrrlrr

theorem part_lrlrlrrllrrl : start.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrlrlrrllrrll part_lrlrlrrllrrlr

theorem part_lrlrlrrllrrr : start.l.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7d4f21e13f5223b358e8e47a51ce366c3c8db18d69b361b3366c1ccd9c3a0f25c9acd9a3b0db181eb98a43f1478db1c3b4e0e72743b1b3366c35b3075b1ad607635ac743ad8e80e571c6cd8db0e4f1b63836c7173900fd2e449d671d8da4f2367072e56700
  decide +kernel

theorem part_lrlrlrrllrr : start.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrlrlrrllrrl part_lrlrlrrllrrr

theorem part_lrlrlrrllr : start.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrlrlrrllrl part_lrlrlrrllrr

theorem part_lrlrlrrll : start.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrlrrlll part_lrlrlrrllr

theorem part_lrlrlrrlr : start.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7dc897b9127cb912f96247a4f38f0f27873c0f9b083f890f61e33da47835a7670d81e8ed86793c1ec33b6186b8e6e0f3703c6d8e1d6c1b639b36007a5d23f0f0e787c0ec5ec8f800fcf0f067962d66cd387960c3f4979203a5d269ad3a359b31ad983cb435b31c47d25d287633ace47660d74c36731b60d9a3959ce31ab39c61ad8db0d8d6c6d8d839966cd8d81ab58e70d59cac6b4d81b3635a6b4366ce0f243a5d269d98e70e566cd8c7560e59ce39c0d9b386d8681f4b5a7433a4d1f253807eb6225eba62e45d73172220bcad6b9538713d284
  decide +kernel

theorem part_lrlrlrrl : start.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l (by decide +kernel) part_lrlrlrrll part_lrlrlrrlr

theorem part_lrlrlrrrll : start.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b536a356b8a32d715b38d8c9b4ad9b38711b38d8cb66c6c73846cd84e66ae94ea1c5cada53728d738716ce366c37309b4ad6cc710e66d4e08d5a56ce35a326d2ad6cd1c46cb64ce6c712d69ad1a6cb6635a11d3a85b3635a39c2d9b1b1b3613671b361b985b36366c399b3608d5a9ad1b26b4d6c8d9ad05ad35a364d9b2d46cd830d56b926ae71423a9b50
  decide +kernel

theorem part_lrlrlrrrlrl : start.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7d42f544eb2671d96c8e19ab653a8d9725b3398d430fc457529d698e2b9c59b33450
  decide +kernel

theorem part_lrlrlrrrlrrll : start.l.r.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad9b1b3706cb59b0d6b06b666c1d69b4366c6cd86cd8d9b03b3669b3601ccdc398d6b44e9c738e781ce2d99ce1ccd8396ccd8d980db26d99b01b34d9366c6cd8366c69b3637039d686cd8d9366c6cd80d9a6c9acd6391b66c6c80
  decide +kernel

theorem part_lrlrlrrrlrrlrl : start.l.r.l.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d38ec70eb61dc0d9b1b61b38356b1ab51ae634d6c6c1ad35a0d733986cd8d9b0d66c6cd835a6b40da71b387670ec39cc741b36358d9c9b46ccd81ad35a359ccc6b50e69ad3681cb4dc8d9b1cce60d69b1b34d8d66c1b3635a6b403ace7079c1d8e1ad3a26e71b0f3836cd8d9b07a780d9b1b31b36686b3598e6cc06ccd9c36359b386c36666ccc35a4d5a738e6361cb92d8db1b1b361b06b58d66ac06e64d5d8e3b1835b1ad86cd686b358da1ab626cd8d68d9b0d9b1b361b38d9c1ce399cc0d666cd1b333668035a6b469b4d6a3a1b2e51b36364d9b31b360d9b19b6306cd6366c353658d9c6ce1b26b4d68c0
  decide +kernel

theorem part_lrlrlrrrlrrlrr : start.l.r.l.r.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x768cd7c4ee23c9e418ea7667218d9b1b638e6393671cd8e1ec07356c9ae4d9b01ae64da71cc6b23b640
  decide +kernel

theorem part_lrlrlrrrlrrlr : start.l.r.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lrlrlrrrlrrlrl part_lrlrlrrrlrrlrr

theorem part_lrlrlrrrlrrl : start.l.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lrlrlrrrlrrll part_lrlrlrrrlrrlr
