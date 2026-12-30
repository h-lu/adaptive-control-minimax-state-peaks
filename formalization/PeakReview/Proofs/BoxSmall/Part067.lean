module

public import PeakReview.Proofs.BoxSmall.Part066

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7900 leaves, numbered 519071 through 526970 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ccf31add1e1cec3d81cb9c073b9381dc9b0d9cee70e0de60ec739c738738e701cee4dc80dd1e86fc2376600ec7c5ec3872f4406e8f437e11bb300
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrllrlrrllrrlllrrll pass_llrlllllrrrlrllrllrlrrllrrlllrrlr

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cbc70cda9d365dc3b60f806f8535e3c31cb933cd879b078ec01e3b0399cc73398738d9b06ad356a71d9c3b383b1d81ba7474e80e9d15a6b4d68ec6b60ece1d9c1d8eb0374e8e9d00ed1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r pass_llrlllllrrrlrllrllrlrrllrrlllrrl pass_llrlllllrrrlrllrllrlrrllrrlllrrr

theorem pass_llrlllllrrrlrllrllrlrrllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r pass_llrlllllrrrlrllrllrlrrllrrlllrl pass_llrlllllrrrlrllrllrlrrllrrlllrr

theorem pass_llrlllllrrrlrllrllrlrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l pass_llrlllllrrrlrllrllrlrrllrrllll pass_llrlllllrrrlrllrllrlrrllrrlllr

theorem pass_llrlllllrrrlrllrllrlrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ba3c3a761e0e5ce0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrllrlrrllrrlll pass_llrlllllrrrlrllrllrlrrllrrllr

theorem pass_llrlllllrrrlrllrllrlrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7336b9c737061d3cbd13606e5cdd0e6d823a6bd871c9cb01ce3c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l pass_llrlllllrrrlrllrllrlrrllrrll pass_llrlllllrrrlrllrllrlrrllrrlr

theorem pass_llrlllllrrrlrllrllrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6e70bc7a84d9d3a1b3c9d9078f07c785763b0a3d8ec2bb1d8508
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrllrlrrllrrl pass_llrlllllrrrlrllrllrlrrllrrr

theorem pass_llrlllllrrrlrllrllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrllrlrrllrl pass_llrlllllrrrlrllrllrlrrllrr

theorem pass_llrlllllrrrlrllrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l pass_llrlllllrrrlrllrllrlrrlll pass_llrlllllrrrlrllrllrlrrllr

theorem pass_llrlllllrrrlrllrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1bcc3d0e9dc986ec0e5ce0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrllrlrrll pass_llrlllllrrrlrllrllrlrrlr

theorem pass_llrlllllrrrlrllrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1ea18
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r pass_llrlllllrrrlrllrllrlrrl pass_llrlllllrrrlrllrllrlrrr

theorem pass_llrlllllrrrlrllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r pass_llrlllllrrrlrllrllrlrl pass_llrlllllrrrlrllrllrlrr

theorem pass_llrlllllrrrlrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l pass_llrlllllrrrlrllrllrll pass_llrlllllrrrlrllrllrlr

theorem pass_llrlllllrrrlrllrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e4dc8ec74749d98e8e90dc71ce386f0e39d86e072e4d63966c356a6cb51b38e371369b61e1b620d99b35a0d69a6b639672c1ad8359ac6b47338e670e71c738e0d99cda1d87626ccda6b60ec3b106ccd9b1ad06b4ce59cb1ab435b300
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9a3b3966c0e9d9a0ecc766b41d3b303a751c7a30e74e8e9d071cd59ab0e1cd8e39b4706cdd0ec78763c0dc371b36364d671b21b6c0d66b4c6c6e1b4d72c37601ad36719ce319ba63a5835a6ccd9835a78bc4cd69d1d8ec1a1ad35b300ec6749d8b46cd1b638e70d9c70e6b61b86ce1b370f035a6c6d35cb06d86b70e1ad335b2c72ce583cd0ecd180
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3398e66c36c71ce1b38e0d99cc761ad8e1ad98ec3b1d036ad47339399c8d99b8c6cce6039672c72cd874d5a9ccd8d903659cb91e2ce961b63969a9b3363641b34e6b40d9b46da1ad86cd8f06cd39ad0d6e0d731d81ad8f30e93a7661d21ad35a399cc73390d9c6d8e1b38d9c1b363666c35b1b3601cb3c58d68d5a9cb4d46ce38d93671c78e01e38e4ec5c8e9668d69a9ccd36686b370d9c35a6b87380d99ad8d9cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x766c38ec70db3561c78e0db64e5b21bb0763c1b65a738e390dc3b4780
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l pass_llrlllllrrrlrllrllrrlrlllrlll pass_llrlllllrrrlrllrllrrlrlllrllr

theorem pass_llrlllllrrrlrllrllrrlrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cf383c39d9a1e0e761e1bad0f03d8b3a58d687661d989e9672c6b0ea3b310
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l pass_llrlllllrrrlrllrllrrlrlllrll pass_llrlllllrrrlrllrllrrlrlllrlr

theorem pass_llrlllllrrrlrllrllrrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce9d1d3a0e36ad68e5a72d070e74e8e9d071cd69ad1cb939683836763b0ec7606e1ce66c73398738dc39c7380db56a06e3b1d8763b0370d9cce6399b0e71ce1ce39c06dab500d69b336c70d99b38359cce1acd9c0eb61d6c1d68f40d9ad35a1e63cc3ac75806b4d66cc6cd86b3670d9b07a2c6b5a6b43b1d1d8ec01ad35a6ccd86b4d9b0766730eb607a3d09ad35a3cc7983ac758435a6b4d6c39d0eb61e8335a6b4798ec1d8f080
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7678f0f1e03e5e3872f1c03b3c58778e39c3c787203bc787c07cb939720766c3bc71c9ce3900e9ec79874ec1d3b30e9d06874f4b34c1d3d3a8f43d1e830e9d980
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrllrrlrlllrrl pass_llrlllllrrrlrllrllrrlrlllrrr

theorem pass_llrlllllrrrlrllrllrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r pass_llrlllllrrrlrllrllrrlrlllrl pass_llrlllllrrrlrllrllrrlrlllrr

theorem pass_llrlllllrrrlrllrllrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l pass_llrlllllrrrlrllrllrrlrllll pass_llrlllllrrrlrllrllrrlrlllr

theorem pass_llrlllllrrrlrllrllrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d8ec3b1c3b361e760763b80e9d1d3874f4c3d0399c9cce46d8e3718dc66e30793363b1d86e0d9b1ce3703a599b1ab3658f198db3a41b363699b4039c726dc38e472ce961cb4d4f19cc7334371c6b86ce386cd636b435b0d6c700
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e3c3c70e770786f43c0ec71d386dcb91d83cc3d318397272e478ce63c67306d68dce390db439d1e0e9d86e1b3835a6a7334e6686e370dc70e66d86b61ad8e06d5a9cb4d681ad8e59cb0dad581ab3563969e2c36cd69a839b1b600
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7760db83ce1d83b39c78738f01b72e4e5ce01d9e2f10ed738e403b1d8763b07c5e898f2cec761d3a0f8f00f31dd38c603c6731cce61b74e838db618db61c6db0c1b363a743c536359acd61ce3936787381b5ab035d3866c6d9a35ce39c0db603a74763b066c73393968d99cc73398359ae1b370766c3ad80e6b4d68e9d01d3a3b1d833635a6b473398d9b06cdc39c3ad1e0735a7474e800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrllrrlrllrrl pass_llrlllllrrrlrllrllrrlrllrrr

theorem pass_llrlllllrrrlrllrllrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r pass_llrlllllrrrlrllrllrrlrllrl pass_llrlllllrrrlrllrllrrlrllrr

theorem pass_llrlllllrrrlrllrllrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l pass_llrlllllrrrlrllrllrrlrlll pass_llrlllllrrrlrllrllrrlrllr

theorem pass_llrlllllrrrlrllrllrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x766c3b36a0ec760f2e4e5c86dab50763b03b361b56a6cb99c0763b81b9789cbc436ae5a399b1ccd80ec79b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l pass_llrlllllrrrlrllrllrrlrll pass_llrlllllrrrlrllrllrrlrlr

theorem pass_llrlllllrrrlrllrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e38e783c71cf03e61e87b30f40
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r pass_llrlllllrrrlrllrllrrlrl pass_llrlllllrrrlrllrllrrlrr

theorem pass_llrlllllrrrlrllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l pass_llrlllllrrrlrllrllrrll pass_llrlllllrrrlrllrllrrlr

theorem pass_llrlllllrrrlrllrllrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b3636cd871d49b6c38e90e5b278e371c1cd8d6c71c9d8e390e72d35399a73340e6b46d6c0d6c6b473566ac1b36c0d9b1da33a4ecc5d21b356a36c6731b3361cda38d9c3671b806cd6366cb365c81cb39635a3566ad46cb935c71c83666cda00d9ad1cd8db1c789b6c38ec40
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b97272e436763b8370ec75a1b83b1d9b06ec1d8db3960de00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b93972366f0f0ec761b83761e1cee0f01ce5c9cb473398e67301dc9b90dab53572d01b3b1db073873b0f0763b360dd839b68780e72d3968e6731cce40de2e4f161b56a72d3501b3761e1cecd83d81bb0e39d9c1e80d9dc38e63b61c7630ecd871d8e1b6a6cb6438ec700ee4dc86e671ccd8738e39c6c036763cb939720dd836d6c1e0ec797272e41bb06dad0f01cd8db56a1c78c6db0ce61b56a7334e5a0e3cd870dab356a1c6d8e01bc59cb0e7336399c3c71ce1ce3800
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6ce766c1bb07372ce583d073ce0dd839d9b0780
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.r pass_llrlllllrrrlrllrllrrrllllrrl pass_llrlllllrrrlrllrllrrrllllrrr

theorem pass_llrlllllrrrlrllrllrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.r pass_llrlllllrrrlrllrllrrrllllrl pass_llrlllllrrrlrllrllrrrllllrr

theorem pass_llrlllllrrrlrllrllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l pass_llrlllllrrrlrllrllrrrlllll pass_llrlllllrrrlrllrllrrrllllr

theorem pass_llrlllllrrrlrllrllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6cf1e1d8e1ceb60de0dbcb06f00e6c6d9ce39c0f0f61c36e71c8787a383738e39c6c39c71e3c3701b66b4d681da6e43b606cdc6e1b8e1e3c39c39c780db35a6b40dcb39721b6c00dcb939721cf1c6e1ce361d8f0dc3b1e1b80366c74e39373a1c79886d4d96c8e7961e1b8e1ce38d9c1b371c726b8e390dad69a836b46da0d69b361b6c1b3601b35a36738e3939c71c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l pass_llrlllllrrrlrllrllrrrllll pass_llrlllllrrrlrllrllrrrlllr

theorem pass_llrlllllrrrlrllrllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x72f1396e30
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l pass_llrlllllrrrlrllrllrrrlll pass_llrlllllrrrlrllrllrrrllr

theorem pass_llrlllllrrrlrllrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7363b878798f076cd83d83b35a1d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l pass_llrlllllrrrlrllrllrrrll pass_llrlllllrrrlrllrllrrrlr

theorem pass_llrlllllrrrlrllrllrrrrlllllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6e5b272d9c0db560f361e0dcb3961b6c1d8f0372e70dce06d69ad1ad35a079c36cda81b39668e6b4cd6983b1b5b00f19e266b4e8ec760c6b4d3566cb64738e4e7181ae97898d6b4d606aec78763c18d699ce38e4d671cc35835b31ad9cb180e5a72d1cce6399cc1b38dad3535a6b41c3671b668e0dd3a19b1ad69ad0d6c6b61b358e6c0dc1b33636ac6bc46c03c786e1b8e1d3b0dc371c1ada6b43a3b13ad361d1d21ad35a397272d0dad871b386e38e61b63566cb0f0db1c39b4786ce00
  decide +kernel
